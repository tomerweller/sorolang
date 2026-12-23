"""Independent oracle for the stock alloc probes, not an interval exemption."""
from hashlib import sha256
from struct import pack

from stock import DEPLOYER, INSTANCE, expected, run

PINS = ("3d3bd4fd94500ff93614252f3f4f4189967c829e5329b3521ef18dac337a0696",
        "cb3d5d3b00812a8712465baf756b3ffc476cb57e6d36a7c8f02a3052be5e54bf")
MAX = 2**32 - 1
SORO_CLIFF, SDK_CLIFF = 533037, 489023
STATE = [[INSTANCE, "e8b7c91434c815ef2401aeae18d05afbdb5da0954f69d5926b98cbc822dfe254", 4095]]
CREATE = [[DEPLOYER, "57b7c75776bd1264c51a4869c82721cf1338c9fb7f324e449007ad9fe2425b4f"]]
OVERFLOW = "Error(WasmVm(InvalidAction))"
BUDGET = "Error(Budget(ExceededLimit))"


def required_counts():
    counts = {0, 1, 2, 16385, 92681, 92682, 92683, 92684, 500000, 1_000_000, MAX}
    for power in (2, 13, 15, 16, 17, 18):
        n = 2**power
        counts.update((n - 1, n, n + 1))
    counts.update((524288, 524289, 524290, 533035))
    # Reconstruct the required search paths from the reviewed cutoffs, never
    # from a run's reported budget errors or lists of observed inputs.
    for first in (SDK_CLIFF, SORO_CLIFF):
        counts.update((first - 1, first, first + 1))
        lo, hi = 92683, MAX
        while hi - lo > 1:
            mid = (lo + hi) // 2
            counts.add(mid)
            if mid < first:
                lo = mid
            else:
                hi = mid
    return sorted(counts)


def arguments(n=None):
    # SCV_VEC, Some, length, then (SCV_U32, value) for sum.
    raw = pack(">III", 16, 1, 0) if n is None else pack(">IIIII", 16, 1, 1, 3, n)
    return sha256(raw).hexdigest()


def manifest():
    deploy = expected("Void", [], STATE, CREATE)
    recover = expected("U32(10)", STATE, STATE, [])
    for n in required_counts():
        case = f"sum({n})"
        yield case, 0, "__constructor", arguments(), deploy, deploy
        total = n * (n - 1) // 2
        normal = f"U32({total})" if total <= MAX else OVERFLOW
        pair = [expected(normal if n < first else BUDGET, STATE, STATE, [])
                for first in (SORO_CLIFF, SDK_CLIFF)]
        yield case, 1, "sum", arguments(n), *pair
        yield case, 2, "sum", arguments(5), recover, recover


if __name__ == "__main__":
    if not run("alloc", PINS, manifest(), "allocation::paired_allocation_limits"):
        raise SystemExit("Stellar allocation MISMATCH")
