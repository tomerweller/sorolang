"""Negative controls for the per-invocation stock evidence gate."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import unittest

import security
import stock


def sample(spec, pins):
    case, ordinal, operation, args, a, b = deepcopy(spec)
    costs = [1] * 16
    return dict(case=case, ordinal=ordinal, operation=operation, input=args,
                soro=dict(a, sha256=pins[0], costs=costs.copy()),
                sdk=dict(b, sha256=pins[1], costs=costs.copy()))


class Evidence(unittest.TestCase):
    def test_account(self):
        specs = list(security.manifest("local::distinct_signers"))
        rows = [sample(spec, security.PINS) for spec in specs]

        def accepted(observed):
            with redirect_stdout(StringIO()):
                return stock.report("account", security.PINS, specs, observed)

        self.assertTrue(accepted(rows))
        for invalid in [[], rows[:-1], rows + rows[:1], [rows[1], *rows[1:]], rows[::-1]]:
            self.assertFalse(accepted(invalid))
        for field in ("case", "ordinal", "operation", "input"):
            wrong = deepcopy(rows)
            wrong[0][field] = "different"
            self.assertFalse(accepted(wrong))
        for side in ("soro", "sdk"):
            for field in ("sha256", "outcome", "success", "costs"):
                wrong = deepcopy(rows)
                del wrong[1][side][field]
                self.assertFalse(accepted(wrong))
            for field in rows[0][side]["effects"]:
                wrong = deepcopy(rows)
                del wrong[0][side]["effects"][field]
                self.assertFalse(accepted(wrong))
        # Agreement on either side's outcome is not the reviewed difference.
        wrong = deepcopy(rows)
        wrong[1]["sdk"]["outcome"] = "Void"
        wrong[1]["sdk"]["success"] = True
        self.assertFalse(accepted(wrong))
        for i in range(16):
            wrong = deepcopy(rows)
            wrong[0]["soro"]["costs"][i] += 1
            self.assertFalse(accepted(wrong))
