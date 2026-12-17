import unittest
from pathlib import Path

from measurements import RESOURCE_FIELDS, check_costs, soro_sources, stellar_measurements


class SourceAccounting(unittest.TestCase):
    def test_private_settlement_is_counted_once(self):
        numbered = Path("examples/swap/swap.soro")
        sibling = Path("examples/soroban-examples/atomic_swap/sdk_swap.soro")
        helper = Path("packages/exchange/settle.soro")
        for entry in (numbered, sibling):
            self.assertEqual(soro_sources([entry]), [entry, helper])
        self.assertEqual(soro_sources([numbered, sibling]), [numbered, helper, sibling])
        matcher = Path("examples/soroban-examples/atomic_multiswap/atomic_multiswap.soro")
        self.assertEqual(soro_sources([matcher]), [matcher])


class CostGates(unittest.TestCase):
    def test_regression_cannot_be_offset_by_another_operation(self):
        self.assertEqual(len(RESOURCE_FIELDS), 16)
        reference = ",".join(["10"] * 17)
        lower = ",".join(["1"] * 17)
        for i, metric in enumerate(("bytes", *RESOURCE_FIELDS)):
            counters = ["1"] * 17
            counters[i] = "11"
            with self.subTest(metric=metric), self.assertRaisesRegex(SystemExit, f"pool.swap {metric}"):
                stellar_measurements(f"""MEASURE,pool,swap,soro,{','.join(counters)}
MEASURE,pool,swap,rust,{reference}
MEASURE,pool,deposit,soro,{lower}
MEASURE,pool,deposit,rust,{reference}""")

    def test_missing_costs_are_not_zero(self):
        for values in (["1"] * 16, ["0"] * 17, ["1"] * 16 + ["-1"]):
            with self.assertRaisesRegex(SystemExit, "invalid resource vector"):
                stellar_measurements(f"MEASURE,pool,swap,soro,{','.join(values)}\n"
                                     f"MEASURE,pool,swap,rust,{','.join(['1'] * 17)}")

    def test_duplicate_cannot_mask_a_regression(self):
        with self.assertRaisesRegex(SystemExit, "Unexpected measurement"):
            stellar_measurements("""MEASURE,pool,swap,soro,1,11,1,0,0
MEASURE,pool,swap,soro,1,1,1,0,0
MEASURE,pool,swap,rust,10,10,10,1,1""")

    def test_rejected_blend_operation(self):
        with self.assertRaisesRegex(SystemExit, "memory"):
            check_costs("blend/pool #2 submit (rejected)", {"cpu": [1, 10], "memory": [11, 10]})
