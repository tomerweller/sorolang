// SPDX-License-Identifier: MIT
import linked.Ledger;
import linked.Paths;
import java.nio.file.Path;
import java.util.*;
import static linked.Paths.*;
import static linked.Ledger.*;

/** One transaction, three deployed WASMs, four independent symbolic amounts. */
public class LinkedSwap {
    static final long A = 0x10000004dL, B = 0x20000004dL, X = 0x30000004dL, Y = 0x40000004dL, SWAP = 0x50000004dL;
    static final long INSUFFICIENT = (100L << 32) | 3, LATE = (2L << 32) | 3, CHILD = (103L << 32) | 3;
    static Key balance(long asset, long owner) { return new Key(asset, 1, List.of(symbol("Balance"), owner)); }
    static String amount(String n) { return "(bvor (bvshl " + n + " " + val(8) + ") " + val(11) + ")"; }
    static String sub(String a, String b) { return "(bvsub " + a + " " + b + ")"; }
    static void check(Paths p, String what, boolean ok) { p.prove(what, Boolean.toString(ok)); }

    static void verify(String name, Path swap, Path first, Path second, long error) throws Exception {
        Paths.verify(name, p -> {
            Ledger ledger = new Ledger(p);
            ledger.deploy(SWAP, swap);
            ledger.deploy(X, first);
            ledger.deploy(Y, second);
            for (long who : new long[]{A, B, SWAP}) ledger.authorize(who);
            String[] offer = {p.u32(), p.u32()}, due = {p.u32(), p.u32()};
            long[] tokens = {X, Y}, sellers = {A, B};
            for (int i = 0; i < 2; i++) {
                p.assume("(bvugt " + due[i] + " " + val(0) + ")");
                p.assume("(bvuge " + offer[i] + " " + due[i] + ")");
                String funds = i == 1 && error == INSUFFICIENT ? sub(offer[i], val(1)) : offer[i];
                ledger.seed(balance(tokens[i], sellers[i]), amount(funds), 10);
                ledger.seed(new Key(tokens[i], 2, List.of(symbol("Paused"))), val(0), 10);
            }
            var before = ledger.storage();
            Result result = ledger.transact(SWAP, "swap", val(A), val(B), val(X), val(Y),
                amount(offer[0]), amount(due[1]), amount(offer[1]), amount(due[0]));
            check(p, "outcome", result.error() == error);
            int transfers = error == INSUFFICIENT || error == CHILD ? 4 : 6;
            check(p, "attempt count", ledger.attempts().size() == transfers + 1);
            int writes = error == INSUFFICIENT ? 6 : error == CHILD ? 8 : 12;
            check(p, "writes before exit", ledger.writes().size() == writes);
            for (int i = 0; i < writes; i++) {
                check(p, "write namespace", ledger.writes().get(i).contract() == tokens[i / 6]);
            }
            check(p, "event count", ledger.events().size() == (error == 0 ? 6 : 0));
            if (error != 0) {
                // Includes absent keys, both token namespaces and any TTL extensions.
                check(p, "rollback", ledger.storage().equals(before));
            } else {
                p.prove("return", eq(result.value(), val(VOID)));
                for (long token : tokens) {
                    Key paused = new Key(token, 2, List.of(symbol("Paused")));
                    check(p, "pause state", before.get(paused).equals(ledger.storage().get(paused)));
                }
            }
            for (int i = 0; i < 2; i++) {
                long asset = tokens[i], seller = sellers[i], buyer = sellers[1-i];
                String refund = sub(offer[i], due[i]);
                if (error == 0) {
                    for (long who : new long[]{seller, buyer, SWAP}) {
                        var entry = ledger.storage().get(balance(asset, who));
                        check(p, "balance key", entry != null);
                        String expected = who == seller ? refund : who == buyer ? due[i] : val(0);
                        p.prove("balance " + i + ":" + who, eq(entry.value(), amount(expected)));
                        // Seller and escrow are read while present, exercising the
                        // same lifetime writes that an abort must roll back.
                        if (who != buyer) check(p, "lifetime", entry.ttl() == 518400);
                    }
                }
                for (int j = 0; j < 3 && 3*i+j < transfers; j++) {
                    int index = 3*i+j;
                    var call = ledger.attempts().get(index+1);
                    long from = j == 0 ? seller : SWAP, to = j == 0 ? SWAP : j == 1 ? buyer : seller;
                    String payment = amount(j == 0 ? offer[i] : j == 1 ? due[i] : refund);
                    check(p, "dispatch", call.address() == asset && call.method().equals("transfer"));
                    p.prove("from", eq(call.args().get(0), val(from)));
                    p.prove("to", eq(call.args().get(1), val(to)));
                    p.prove("amount", eq(call.args().get(2), payment));
                    if (error == 0) {
                        var event = ledger.events().get(index);
                        check(p, "event", event.address() == asset && event.topics().equals(
                            List.of(val(symbol("transfer")), val(from), val(to))));
                        p.prove("event data", eq(event.data(), payment));
                    }
                }
            }
            if (error == 0) check(p, "storage footprint", ledger.storage().size() == 8);
        });
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 6) throw new IllegalArgumentException("expected six compiled modules");
        Path swap = Path.of(args[0]), token = Path.of(args[1]);
        verify("settled", swap, token, token, 0);
        verify("short", swap, token, token, INSUFFICIENT);
        verify("late", Path.of(args[2]), token, token, LATE);
        verify("child", swap, token, Path.of(args[5]), CHILD);
        for (int i = 3; i <= 4; i++) {
            String label = i == 3 ? "caller" : "callee";
            try {
                verify(label, i == 3 ? Path.of(args[i]) : swap, token, i == 4 ? Path.of(args[i]) : token, 0);
                throw new AssertionError("missed " + label + " mutation");
            } catch (Paths.Violation detected) {
                if (!detected.getMessage().startsWith("balance 1:")) throw detected;
                System.out.println("REFUTED " + label + ": " + detected.getMessage());
            }
        }
    }
}
