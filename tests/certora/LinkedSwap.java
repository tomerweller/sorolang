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

    static void extension(Paths p, Iterator<Write> trace, Call call, long owner, long ttl) {
        if (!trace.hasNext()) throw new AssertionError("truncated trace");
        var w = trace.next();
        check(p, "extension", w.operation().equals("l.7") && w.key().equals(balance(call.address(), owner))
            && w.invocation() == call.invocation() && w.depth() == 2 && w.before().ttl() == ttl
            && w.after().ttl() == 518400 && w.before().value().equals(w.after().value()));
    }

    static void verify(String name, Path swap, Path first, Path second, long error) throws Exception {
        Paths.verify(name, p -> {
            Ledger ledger = new Ledger(p);
            ledger.deploy(SWAP, swap);
            ledger.deploy(X, first);
            ledger.deploy(Y, second);
            for (long who : new long[]{A, B, SWAP}) ledger.authorize(who);
            String[] offer = {p.u32(), p.u32()}, due = {p.u32(), p.u32()};
            if (name.equals("displaced")) {
                p.assume(eq(offer[1], val(5001)));
                p.assume(eq(due[1], val(4500)));
            }
            long[] tokens = {X, Y}, sellers = {A, B};
            for (int i = 0; i < 2; i++) {
                p.assume("(bvugt " + due[i] + " " + val(0) + ")");
                p.assume("(bvuge " + offer[i] + " " + due[i] + ")");
                String funds = i == 1 && error == INSUFFICIENT ? sub(offer[i], val(1)) : offer[i];
                ledger.seed(balance(tokens[i], sellers[i]), amount(funds), 1);
            }
            var before = ledger.storage();
            Result result = ledger.transact(SWAP, "swap", val(A), val(B), val(X), val(Y),
                amount(offer[0]), amount(due[1]), amount(offer[1]), amount(due[0]));
            check(p, "outcome", result.error() == error);
            int transfers = error == INSUFFICIENT || error == CHILD ? 4 : 6;
            check(p, "attempt count", ledger.attempts().size() == transfers + 1);
            int writes = error == INSUFFICIENT ? 6 : error == CHILD ? 8 : 12;
            var trace = ledger.writes().iterator();
            check(p, "auth count", ledger.requests().size() == transfers + 2);
            check(p, "event attempts", ledger.emissions().size() == (error == CHILD ? 3 : writes / 2));
            check(p, "event count", ledger.events().size() == (error == 0 ? 6 : 0));
            if (error != 0) {
                // Includes absent keys, both token namespaces and any TTL extensions.
                check(p, "rollback", ledger.storage().equals(before));
            } else {
                p.prove("return", eq(result.value(), val(VOID)));
                for (long token : tokens) {
                    Key paused = new Key(token, 2, List.of(symbol("Paused")));
                    check(p, "pause state", !ledger.storage().containsKey(paused));
                }
            }
            for (int i = 0; i < 2; i++) {
                long asset = tokens[i], seller = sellers[i], buyer = sellers[1-i];
                String refund = sub(offer[i], due[i]);
                var auth = ledger.requests().get(i);
                check(p, "seller auth", auth.invocation() == 0 && auth.contract() == SWAP && auth.principal() == seller
                    && auth.scope().size() == 4);
                var scope = List.of(val(asset), val(tokens[1-i]), amount(offer[i]), amount(due[1-i]));
                for (int k = 0; k < 4; k++) p.prove("scope", eq(auth.scope().get(k), scope.get(k)));
                if (error == 0) {
                    for (long who : new long[]{seller, buyer, SWAP}) {
                        var entry = ledger.storage().get(balance(asset, who));
                        check(p, "balance key", entry != null);
                        String expected = who == seller ? refund : who == buyer ? due[i] : val(0);
                        p.prove("balance " + i + ":" + who, eq(entry.value(), amount(expected)));
                        // Seller and escrow are read while present, exercising the
                        // same lifetime writes that an abort must roll back.
                        check(p, "lifetime", entry.ttl() == (who == buyer ? 1 : 518400));
                    }
                }
                for (int j = 0; j < 3 && 3*i+j < transfers; j++) {
                    int index = 3*i+j;
                    var call = ledger.attempts().get(index+1);
                    long from = j == 0 ? seller : SWAP, to = j == 0 ? SWAP : j == 1 ? buyer : seller;
                    String payment = amount(j == 0 ? offer[i] : j == 1 ? due[i] : refund);
                    check(p, "dispatch", call.invocation() == index+1 && call.kind().equals("d._")
                        && call.address() == asset && call.method().equals("transfer"));
                    check(p, "transfer auth", ledger.requests().get(index+2).equals(new Auth(asset, from, null, call.invocation())));
                    p.prove("from", eq(call.args().get(0), val(from)));
                    p.prove("to", eq(call.args().get(1), val(to)));
                    p.prove("amount", eq(call.args().get(2), payment));
                    // Each present balance read requests an extension, even
                    // when an earlier transfer already extended the entry.
                    extension(p, trace, call, from, j == 2 ? 518400 : 1);
                    if (2*index < writes) {
                        var debit = trace.next();
                        if (j == 2) extension(p, trace, call, to, 518400);
                        var credit = trace.next();
                        check(p, "debit and credit", debit.key().equals(balance(asset, from))
                            && debit.invocation() == call.invocation() && credit.invocation() == call.invocation()
                            && credit.key().equals(balance(asset, to)) && debit.depth() == 2 && credit.depth() == 2
                            && debit.before().ttl() == 518400 && debit.after().ttl() == 518400
                            && credit.after().ttl() == (j == 2 ? 518400 : 1)
                            && debit.operation().equals("l._") && credit.operation().equals("l._"));
                        p.prove("pre-debit", eq(debit.before().value(), amount(j == 2 ? refund : offer[i])));
                        p.prove("debit", eq(debit.after().value(), amount(j == 1 ? refund : val(0))));
                        check(p, "credit presence", (credit.before() == null) == (j != 2));
                        if (j == 2) p.prove("pre-credit", eq(credit.before().value(), amount(val(0))));
                        p.prove("credit", eq(credit.after().value(), payment));
                    }
                    if (index < ledger.emissions().size()) {
                        var event = ledger.emissions().get(index);
                        check(p, "event", event.invocation() == call.invocation() && event.address() == asset && event.topics().equals(
                            List.of(val(symbol("transfer")), val(from), val(to))));
                        p.prove("event data", eq(event.data(), payment));
                    }
                }
            }
            check(p, "complete write trace", !trace.hasNext());
            if (error == 0) check(p, "storage footprint", ledger.storage().size() == 6
                && ledger.events().equals(ledger.emissions()));
        });
    }

    public static void main(String[] args) throws Exception {
        if (args.length != 8) throw new IllegalArgumentException("expected eight compiled modules");
        Path swap = Path.of(args[0]), token = Path.of(args[1]);
        verify("settled", swap, token, token, 0);
        verify("short", swap, token, token, INSUFFICIENT);
        verify("late", Path.of(args[2]), token, token, LATE);
        verify("child", swap, token, Path.of(args[5]), CHILD);
        refute("displaced", "transfer auth ", swap, token, Path.of(args[6]));
        refute("omitted", "extension ", swap, token, Path.of(args[7]));
        refute("caller", "balance 1:", Path.of(args[3]), token, token);
        refute("callee", "balance 1:", swap, token, Path.of(args[4]));
    }

    static void refute(String label, String property, Path swap, Path first, Path second) throws Exception {
        try {
            verify(label, swap, first, second, 0);
            throw new AssertionError("missed " + label + " mutation");
        } catch (Paths.Violation detected) {
            if (!detected.getMessage().startsWith(property)) throw detected;
            System.out.println("REFUTED " + label + ": " + detected.getMessage());
        }
    }
}
