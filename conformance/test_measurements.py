import unittest
from pathlib import Path

from measurements import check_costs, soro_sources, stellar_measurements


class SourceAccounting(unittest.TestCase):
    def test_private_settlement_is_counted_once(self):
        numbered = Path("examples/swap/swap.soro")
        sibling = numbered.with_name("sdk_swap.soro")
        helper = Path("packages/exchange/settle.soro")
        for entry in (numbered, sibling):
            self.assertEqual(soro_sources([entry]), [entry, helper])
        self.assertEqual(soro_sources([numbered, sibling]), [numbered, helper, sibling])
        matcher = Path("examples/atomic_multiswap/atomic_multiswap.soro")
        self.assertEqual(soro_sources([matcher]), [matcher])


class CostGates(unittest.TestCase):
    def test_regression_cannot_be_offset_by_another_operation(self):
        for metric, values in [("memory", "1,1,11,0,0"), ("reads", "1,1,0,2,0"),
                               ("writes", "1,1,0,0,2"), ("cpu", "1,11,0,0,0")]:
            with self.subTest(metric=metric), self.assertRaisesRegex(SystemExit, f"pool.swap {metric}"):
                stellar_measurements(f"""MEASURE,pool,swap,soro,{values}
MEASURE,pool,swap,rust,10,10,10,1,1
MEASURE,pool,deposit,soro,1,1,1,1,1
MEASURE,pool,deposit,rust,100,100,100,100,100""")

    def test_duplicate_cannot_mask_a_regression(self):
        with self.assertRaisesRegex(SystemExit, "Unexpected measurement"):
            stellar_measurements("""MEASURE,pool,swap,soro,1,11,1,0,0
MEASURE,pool,swap,soro,1,1,1,0,0
MEASURE,pool,swap,rust,10,10,10,1,1""")

    def test_rejected_blend_operation(self):
        with self.assertRaisesRegex(SystemExit, "memory"):
            check_costs("blend/pool #2 submit (rejected)", {"cpu": [1, 10], "memory": [11, 10]})
