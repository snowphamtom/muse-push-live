import copy
import unittest

from muse_master_solvency_engine import (
    AXIS_NAMES,
    AxisDimension,
    GeomagneticTelemetryFilter,
    HashChainedLedger,
    NonCompensatingGate,
    SturmianArithmetic,
    ZKPlonkVerifier,
)


def vector(interiors, claimed):
    return [
        AxisDimension(name, interior, claim)
        for name, interior, claim in zip(AXIS_NAMES, interiors, claimed)
    ]


class GateTests(unittest.TestCase):
    def test_grant_and_non_compensation(self):
        self.assertEqual(
            NonCompensatingGate.evaluate(vector([1] * 8, [1] * 8)),
            ("GRANT", 0),
        )
        # A large Quantity surplus cannot compensate a Causality deficit.
        self.assertEqual(
            NonCompensatingGate.evaluate(
                vector([0, 0, 10_000, 10, 0, 0, 0, 0],
                       [0, 0, 0, 11, 0, 0, 0, 0])
            ),
            ("REFUSE (Mask: 0x08)", 0x08),
        )

    def test_exactly_eight_named_nonnegative_integer_axes(self):
        with self.assertRaises(ValueError):
            NonCompensatingGate.evaluate(vector([1] * 7, [0] * 7))
        wrong = vector([1] * 8, [0] * 8)
        wrong[0] = AxisDimension("Wrong", 1, 0)
        with self.assertRaises(ValueError):
            NonCompensatingGate.evaluate(wrong)
        with self.assertRaises(ValueError):
            AxisDimension(AXIS_NAMES[0], -1, 0)
        with self.assertRaises(TypeError):
            AxisDimension(AXIS_NAMES[0], True, 0)


class SturmianTests(unittest.TestCase):
    def test_complement_pairs_and_bounds(self):
        for a, b in [(407096, 251654), (209668, 449082)]:
            result = SturmianArithmetic.add_21bit(a, b)
            self.assertEqual(result["raw_sum"], 658750)
            self.assertEqual(result["reduced_sum"], 0)
            self.assertFalse(result["hazard_20bit_detected"])
            self.assertTrue(result["widened_21bit_passed"])

        edge = SturmianArithmetic.add_21bit(658749, 658749)
        self.assertEqual(edge["raw_sum"], 1317498)
        self.assertEqual(edge["quotient"], 1)
        self.assertEqual(edge["reduced_sum"], 658748)
        self.assertTrue(edge["hazard_20bit_detected"])
        self.assertTrue(edge["widened_21bit_passed"])

        with self.assertRaises(ValueError):
            SturmianArithmetic.add_21bit(658750, 0)


class FieldIdentityTests(unittest.TestCase):
    def test_supplied_identity(self):
        result = ZKPlonkVerifier.verify_proof()
        self.assertEqual(result["lhs_gate"], 165)
        self.assertEqual(result["rhs_gate"], 165)
        self.assertEqual(result["quotient_t_z"], 87)
        self.assertEqual(result["vanishing_z_H"], 188)
        self.assertTrue(result["gate_valid"])
        self.assertTrue(result["pedersen_homomorphism_valid"])

    def test_challenge_in_subgroup_refuses_division(self):
        for z in (1, 64):
            with self.assertRaises(ValueError):
                ZKPlonkVerifier.verify_proof(z)


class GeomagneticFilterTests(unittest.TestCase):
    def test_unknown_residual_is_not_invented(self):
        result = GeomagneticTelemetryFilter.filter_telemetry({"unknown": 0.5})
        self.assertIsNone(result["residual_volume"]["unknown"]["residual"])
        self.assertEqual(
            result["residual_volume"]["unknown"]["status"], "unknown_reference"
        )

    def test_explicit_tolerance(self):
        result = GeomagneticTelemetryFilter.filter_telemetry(
            {"dipole_B0_uT": 29.75}, tolerance=0.1
        )
        self.assertIn("dipole_B0_uT", result["admitted_volume"])


class LedgerTests(unittest.TestCase):
    def test_chain_and_tamper_detection(self):
        ledger = HashChainedLedger()
        dims = vector([2] * 8, [1] * 8)
        decision, mask = NonCompensatingGate.evaluate(dims)
        ledger.append_entry("TEST", dims, decision, mask, timestamp=123.0)
        self.assertTrue(ledger.verify_chain())

        tampered = copy.deepcopy(ledger)
        tampered.chain[0]["vector"][0]["I"] = 999
        self.assertFalse(tampered.verify_chain())

    def test_decision_must_match_vector(self):
        ledger = HashChainedLedger()
        dims = vector([0] * 8, [1] + [0] * 7)
        with self.assertRaises(ValueError):
            ledger.append_entry("BAD", dims, "GRANT", 0, timestamp=123.0)


if __name__ == "__main__":
    unittest.main()
