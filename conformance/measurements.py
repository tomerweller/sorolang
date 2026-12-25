"""Shared source accounting and resource order for the comparison reports."""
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


# Same order as src/test_runner/meter/resources.rs. Keep the two read
# counters separate until after the per-invocation regression check.
RESOURCE_FIELDS = (
    "cpu", "memory", "disk_reads", "memory_reads", "writes", "disk_read_bytes",
    "write_bytes", "event_bytes", "persistent_rent_ledger_bytes", "persistent_bumps",
    "temporary_rent_ledger_bytes", "temporary_bumps", "fee", "persistent_rent",
    "temporary_rent", "persistent_rent_div_12",
)
