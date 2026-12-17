"""Shared source accounting and per-operation gates for the comparison reports."""
from pathlib import Path

from upstream import STELLAR_PREFIX


SWAPS = (
    Path("examples/swap/swap.soro"),
    Path("examples", STELLAR_PREFIX, "atomic_swap/sdk_swap.soro"),
)


def soro_sources(entries):
    """Include private implementation files once per measurement."""
    sources = {}
    for entry in entries:
        sources[entry] = None
        for swap in SWAPS:
            if entry.match(str(swap)):
                root = entry.parents[len(swap.parts) - 1]
                sources[root / "packages/exchange/settle.soro"] = None
    return list(sources)


def check_costs(label, metrics):
    for metric, (soro, rust) in metrics.items():
        if soro > rust:
            raise SystemExit(f"{label} {metric}: Soro {soro} exceeds Rust {rust}")


# Same order as src/test_runner/meter/resources.rs. Keep the two read
# counters separate until after the per-invocation regression check.
RESOURCE_FIELDS = (
    "cpu", "memory", "disk_reads", "memory_reads", "writes", "disk_read_bytes",
    "write_bytes", "event_bytes", "persistent_rent_ledger_bytes", "persistent_bumps",
    "temporary_rent_ledger_bytes", "temporary_bumps", "fee", "persistent_rent",
    "temporary_rent", "persistent_rent_div_12",
)


def stellar_measurements(log):
    rows = {}
    for line in log.splitlines():
        if "MEASURE," not in line:
            continue
        case, op, lang, *values = line.split("MEASURE,", 1)[1].split(",")
        pair = rows.setdefault((case, op), {})
        if lang not in ("soro", "rust") or lang in pair:
            raise SystemExit(f"Unexpected measurement: {line}")
        pair[lang] = list(map(int, values))
    for (case, op), pair in rows.items():
        if len(pair) != 2:
            raise SystemExit(f"{case}.{op}: incomplete pair")
        fields = ("bytes", *RESOURCE_FIELDS)
        for values in pair.values():
            if (len(values) != len(fields) or min(values) < 0
                    or any(values[fields.index(key)] == 0 for key in ("bytes", "cpu", "memory", "fee"))):
                raise SystemExit(f"{case}.{op}: invalid resource vector")
        check_costs(f"{case}.{op}", {name: (a, b) for name, a, b in
                                     zip(fields, pair["soro"], pair["rust"], strict=True)})
    return rows
