#!/usr/bin/env python3
"""
muse_master_solvency_engine.py
Repository: snowphamtom/muse-push-live
Monsters Ink LLC — Epistemic Solvency System

Integrates:
1. An 8-axis non-compensating admission gate mirroring the Lean kernel
2. Sturmian modulo 658,750 complement arithmetic with explicit 21-bit bounds
3. A finite-field F_257 PLONK-shaped identity and Pedersen homomorphism check
   (a small algebraic self-test, not a zero-knowledge or range proof)
4. A supplied-reference geomagnetic residual filter (not an IGRF/WMM model)
5. A SHA-256 hash-chained audit ledger
"""

from __future__ import annotations

import copy
import hashlib
import json
import math
import re
import time
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple


def _require_int(value: Any, field: str) -> int:
    """Return value only when it is a genuine int (bool is rejected)."""
    if type(value) is not int:
        raise TypeError(f"{field} must be an int, got {type(value).__name__}")
    return value


# ==============================================================================
# 1. 8-AXIS VECTOR NON-COMPENSATION GATE (LEAN 4 REPLICA)
# ==============================================================================

AXIS_NAMES = [
    "Energy (E)", "Topology (T)", "Quantity (Q)", "Causality (C)",
    "Mechanism (M)", "Uncertainty (U)", "Biophysical (B)", "Cryptographic (K)"
]


@dataclass(frozen=True)
class AxisDimension:
    name: str
    interior: int
    claimed: int

    def __post_init__(self) -> None:
        if not isinstance(self.name, str) or not self.name:
            raise TypeError("name must be a non-empty str")
        _require_int(self.interior, "interior")
        _require_int(self.claimed, "claimed")
        if self.interior < 0 or self.claimed < 0:
            raise ValueError("interior and claimed must be non-negative")

    @property
    def delta(self) -> int:
        return self.interior - self.claimed

    @property
    def ok(self) -> bool:
        return self.delta >= 0


class NonCompensatingGate:
    """
    Enforce the non-compensation invariant over exactly eight axes.

    A surplus on one axis cannot offset a deficit on another. Grant iff the
    fault mask is zero, equivalently every delta is non-negative.
    """

    @staticmethod
    def _validate(vector: Sequence[AxisDimension]) -> List[AxisDimension]:
        dims = list(vector)
        if len(dims) != len(AXIS_NAMES):
            raise ValueError(
                f"vector must contain exactly {len(AXIS_NAMES)} axes, got {len(dims)}"
            )
        for idx, dim in enumerate(dims):
            if not isinstance(dim, AxisDimension):
                raise TypeError(f"axis {idx} must be an AxisDimension")
            if dim.name != AXIS_NAMES[idx]:
                raise ValueError(
                    f"axis {idx} must be {AXIS_NAMES[idx]!r}, got {dim.name!r}"
                )
        return dims

    @classmethod
    def compute_fault_mask(cls, vector: Sequence[AxisDimension]) -> int:
        mask = 0
        for idx, dim in enumerate(cls._validate(vector)):
            if not dim.ok:
                mask |= 1 << idx
        return mask

    @classmethod
    def evaluate(cls, vector: Sequence[AxisDimension]) -> Tuple[str, int]:
        mask = cls.compute_fault_mask(vector)
        if mask == 0:
            return "GRANT", 0x00
        return f"REFUSE (Mask: 0x{mask:02X})", mask


# ==============================================================================
# 2. STURMIAN MODULO 658,750 COMPLEMENT ARITHMETIC
# ==============================================================================

STURMIAN_MODULUS = 658750
MAX_20BIT_VAL = (1 << 20) - 1
MAX_21BIT_VAL = (1 << 21) - 1


class SturmianArithmetic:
    """
    Evaluate complement pairs modulo 658,750.

    Phi:   407096 + 251654 = 658750 == 0 (mod 658750)
    Theta: 209668 + 449082 = 658750 == 0 (mod 658750)

    Operands are canonical residues in [0, 658750). Their largest possible
    sum is 1,317,498, which fits in 21 bits but can exceed a 20-bit register.
    Python integers do not overflow; the flags report the fixed-width bounds.
    """

    @staticmethod
    def add_21bit(a: int, b: int) -> Dict[str, Any]:
        _require_int(a, "a")
        _require_int(b, "b")
        for field, value in (("a", a), ("b", b)):
            if not 0 <= value < STURMIAN_MODULUS:
                raise ValueError(
                    f"{field} must be a canonical residue in [0, {STURMIAN_MODULUS})"
                )
        raw_sum = a + b
        quotient, reduced_sum = divmod(raw_sum, STURMIAN_MODULUS)
        return {
            "operand_a": a,
            "operand_b": b,
            "raw_sum": raw_sum,
            "quotient": quotient,
            "reduced_sum": reduced_sum,
            "hazard_20bit_detected": raw_sum > MAX_20BIT_VAL,
            "widened_21bit_passed": raw_sum <= MAX_21BIT_VAL,
        }


# ==============================================================================
# 3. FINITE-FIELD F_257 ALGEBRAIC SELF-TEST
# ==============================================================================

P_FIELD = 257
GROUP_ORDER = P_FIELD - 1


class ZKPlonkVerifier:
    """
    Check a PLONK-shaped quotient identity over F_257.

    The supplied selector/wire evaluations define lhs_gate. For a challenge
    outside the order-8 subgroup H, t(z) is then solved as lhs_gate / Z_H(z),
    so lhs_gate == t(z) * Z_H(z) is an algebraic consistency identity. It is
    not, by itself, a zero-knowledge proof, a range proof, or evidence that
    the supplied evaluations came from a committed witness/polynomial.

    The Pedersen check likewise verifies only the homomorphism equation in
    the tiny multiplicative group F_257^*; it provides no practical hiding
    or binding security.
    """

    @staticmethod
    def verify_proof(z: int = 218) -> Dict[str, Any]:
        _require_int(z, "z")
        if not 0 <= z < P_FIELD:
            raise ValueError(f"z must be a canonical F_{P_FIELD} element")

        # Supplied circuit selector/wire evaluations at z.
        q_L, a_z = 87, 208
        q_R, b_z = 93, 193
        q_O, c_z = 164, 43
        q_M = 176
        q_C = 87

        term_L = (q_L * a_z) % P_FIELD
        term_R = (q_R * b_z) % P_FIELD
        term_O = (q_O * c_z) % P_FIELD
        term_M = (q_M * ((a_z * b_z) % P_FIELD)) % P_FIELD
        lhs_gate = (term_L + term_R + term_O + term_M + q_C) % P_FIELD

        # Z_H(z) = z^8 - 1 in F_257. It is zero exactly on H, where the
        # quotient evaluation cannot be recovered by division.
        z_H = (pow(z, 8, P_FIELD) - 1) % P_FIELD
        if z_H == 0:
            raise ValueError("challenge z lies in H, so Z_H(z) = 0 and is not invertible")
        z_H_inv = pow(z_H, -1, P_FIELD)
        t_z = (lhs_gate * z_H_inv) % P_FIELD
        rhs_gate = (t_z * z_H) % P_FIELD

        # Pedersen homomorphism equation C(m1,r1) C(m2,r2)
        # = C(m1+m2, r1+r2) in F_257^*.
        g, h = 3, 5
        m1, r1 = 42, 119
        c1 = (pow(g, m1, P_FIELD) * pow(h, r1, P_FIELD)) % P_FIELD
        m2, r2 = 87, 203
        c2 = (pow(g, m2, P_FIELD) * pow(h, r2, P_FIELD)) % P_FIELD
        c_prod = (c1 * c2) % P_FIELD
        c_expected = (
            pow(g, (m1 + m2) % GROUP_ORDER, P_FIELD)
            * pow(h, (r1 + r2) % GROUP_ORDER, P_FIELD)
        ) % P_FIELD

        return {
            "challenge_z": z,
            "lhs_gate": lhs_gate,
            "rhs_gate": rhs_gate,
            "quotient_t_z": t_z,
            "vanishing_z_H": z_H,
            "gate_valid": lhs_gate == rhs_gate,
            "pedersen_homomorphism_valid": c_prod == c_expected,
            "proof_scope": "algebraic identity only; not ZK or range proof",
        }


# ==============================================================================
# 4. SUPPLIED-REFERENCE GEOMAGNETIC RESIDUAL FILTER
# ==============================================================================

class GeomagneticTelemetryFilter:
    """
    Compare supplied measurements with supplied reference scalars.

    This is not an IGRF-14/WMM2025 field model and does not ingest telemetry:
    it has no location, epoch, coefficient set, or unit conversion. A value is
    admitted only when its absolute residual is within the caller's explicit
    tolerance (exact equality by default). Unknown keys have residual None;
    no residual is invented for them.
    """

    REFERENCE_IGRF14 = {
        "surface_intensity_min_uT": 22.1,
        "surface_intensity_max_uT": 67.0,
        "dipole_B0_uT": 29.7,
        "dipole_moment_Am2": 7.69e22,
        "saa_2026_decline_nT": 25.0,
        "saa_2026_shift_km": 22.0,
    }

    @classmethod
    def filter_telemetry(
        cls,
        measured_data: Dict[str, float],
        *,
        tolerance: float = 0.0,
    ) -> Dict[str, Any]:
        if isinstance(tolerance, bool) or not isinstance(tolerance, (int, float)):
            raise TypeError("tolerance must be a real number")
        tolerance = float(tolerance)
        if not math.isfinite(tolerance) or tolerance < 0:
            raise ValueError("tolerance must be finite and non-negative")

        admitted: Dict[str, Any] = {}
        residuals: Dict[str, Any] = {}
        for key, value in measured_data.items():
            if isinstance(value, bool) or not isinstance(value, (int, float)):
                raise TypeError(f"measurement {key!r} must be a real number")
            measured = float(value)
            if not math.isfinite(measured):
                raise ValueError(f"measurement {key!r} must be finite")

            if key not in cls.REFERENCE_IGRF14:
                residuals[key] = {
                    "measured": measured,
                    "reference": None,
                    "residual": None,
                    "status": "unknown_reference",
                }
                continue

            reference = cls.REFERENCE_IGRF14[key]
            residual = abs(measured - reference)
            record = {
                "measured": measured,
                "reference": reference,
                "residual": residual,
                "status": "admitted" if residual <= tolerance else "residual_bin",
            }
            if residual <= tolerance:
                admitted[key] = record
            else:
                residuals[key] = record

        return {"admitted_volume": admitted, "residual_volume": residuals}


# ==============================================================================
# 5. SHA-256 HASH-CHAINED AUDIT LEDGER
# ==============================================================================

_HEX64 = re.compile(r"^[0-9a-f]{64}$")


class HashChainedLedger:
    """
    Append entries with h_n = SHA-256(h_{n-1} || canonical_json(e_n)).

    The chain is tamper-evident relative to a trusted head hash. It is not
    immutable storage: anyone able to rewrite every entry and the trusted
    head can replace the whole chain.
    """

    def __init__(
        self,
        genesis_hash: str = "0" * 64,
    ) -> None:
        if not isinstance(genesis_hash, str) or not _HEX64.fullmatch(genesis_hash):
            raise ValueError("genesis_hash must be 64 lowercase hexadecimal characters")
        self.genesis_hash = genesis_hash
        self.chain: List[Dict[str, Any]] = []
        self.current_hash = genesis_hash

    @staticmethod
    def _entry_hash(prev_hash: str, entry_without_hash: Dict[str, Any]) -> str:
        encoded = json.dumps(
            entry_without_hash,
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=False,
            allow_nan=False,
        )
        return hashlib.sha256((prev_hash + encoded).encode("utf-8")).hexdigest()

    def append_entry(
        self,
        command: str,
        vector_state: Sequence[AxisDimension],
        decision: str,
        mask: int,
        *,
        timestamp: Optional[float] = None,
    ) -> str:
        if not isinstance(command, str) or not command:
            raise TypeError("command must be a non-empty str")
        if not isinstance(decision, str) or not decision:
            raise TypeError("decision must be a non-empty str")
        _require_int(mask, "mask")
        if not 0 <= mask <= 0xFF:
            raise ValueError("mask must fit in one byte")

        dims = NonCompensatingGate._validate(vector_state)
        expected_decision, expected_mask = NonCompensatingGate.evaluate(dims)
        if decision != expected_decision or mask != expected_mask:
            raise ValueError(
                "decision/mask do not match the gate evaluation for vector_state"
            )

        if timestamp is None:
            timestamp = time.time()
        if isinstance(timestamp, bool) or not isinstance(timestamp, (int, float)):
            raise TypeError("timestamp must be a real number")
        timestamp = float(timestamp)
        if not math.isfinite(timestamp):
            raise ValueError("timestamp must be finite")

        entry: Dict[str, Any] = {
            "seq": len(self.chain) + 1,
            "timestamp": timestamp,
            "command": command,
            "vector": [
                {
                    "name": dim.name,
                    "I": dim.interior,
                    "C": dim.claimed,
                    "delta": dim.delta,
                }
                for dim in dims
            ],
            "decision": decision,
            "mask": mask,
            "prev_hash": self.current_hash,
        }
        entry["hash"] = self._entry_hash(self.current_hash, entry)
        self.chain.append(copy.deepcopy(entry))
        self.current_hash = entry["hash"]
        return entry["hash"]

    def verify_chain(self) -> bool:
        prev = self.genesis_hash
        for expected_seq, block in enumerate(self.chain, start=1):
            try:
                if block["seq"] != expected_seq or block["prev_hash"] != prev:
                    return False
                dims = [
                    AxisDimension(item["name"], item["I"], item["C"])
                    for item in block["vector"]
                ]
                if [dim.delta for dim in dims] != [
                    item["delta"] for item in block["vector"]
                ]:
                    return False
                decision, mask = NonCompensatingGate.evaluate(dims)
                if block["decision"] != decision or block["mask"] != mask:
                    return False
                entry_without_hash = {
                    key: block[key]
                    for key in (
                        "seq",
                        "timestamp",
                        "command",
                        "vector",
                        "decision",
                        "mask",
                        "prev_hash",
                    )
                }
                if self._entry_hash(prev, entry_without_hash) != block["hash"]:
                    return False
            except (KeyError, TypeError, ValueError):
                return False
            prev = block["hash"]
        return prev == self.current_hash


# ==============================================================================
# MAIN EXECUTION SUITE
# ==============================================================================

def _vector(claimed: Sequence[int], interiors: Sequence[int]) -> List[AxisDimension]:
    return [
        AxisDimension(name, interior, claim)
        for name, interior, claim in zip(AXIS_NAMES, interiors, claimed)
    ]


def main() -> int:
    print("=" * 80)
    print("      MUSE MASTER SOLVENCY ENGINE — REPOSITORY SELF-TEST")
    print("      Location: snowphamtom/muse-push-live")
    print("=" * 80)
    print()

    ledger = HashChainedLedger()

    solvent_vector = _vector(
        claimed=[80, 48, 200, 0, 42, 5, 42, 257],
        interiors=[100, 48, 250, 10, 50, 15, 42, 257],
    )
    verdict1, mask1 = NonCompensatingGate.evaluate(solvent_vector)
    h1 = ledger.append_entry("EXEC_SOLVENT_RUN", solvent_vector, verdict1, mask1)
    print(f"[1. SOLVENT VECTOR]   Verdict: {verdict1} | Fault Mask: 0x{mask1:02X}")
    print(f"    Ledger Hash Digest: {h1}")

    deficit_vector = _vector(
        claimed=[80, 48, 100, 15, 42, 5, 42, 257],
        interiors=[100, 48, 250, 10, 50, 15, 42, 257],
    )
    verdict2, mask2 = NonCompensatingGate.evaluate(deficit_vector)
    h2 = ledger.append_entry("EXEC_DEFICIT_RUN", deficit_vector, verdict2, mask2)
    print(f"[2. DEFICIT VECTOR]   Verdict: {verdict2} | Fault Mask: 0x{mask2:02X}")
    print(f"    Ledger Hash Digest: {h2}")
    print()

    sturm = SturmianArithmetic.add_21bit(407096, 251654)
    print(
        f"[3. STURMIAN CHECK]  Phi Pair Sum: {sturm['raw_sum']} "
        f"-> Mod 658,750: {sturm['reduced_sum']}"
    )
    print(
        f"    20-Bit Hazard Detected: {sturm['hazard_20bit_detected']} | "
        f"21-Bit Widening Passed: {sturm['widened_21bit_passed']}"
    )
    print()

    zk = ZKPlonkVerifier.verify_proof()
    print(
        f"[4. F257 IDENTITY]    LHS: {zk['lhs_gate']} == RHS: {zk['rhs_gate']} "
        f"(Quotient t(z): {zk['quotient_t_z']})"
    )
    print(
        f"    Identity Valid: {zk['gate_valid']} | "
        f"Pedersen Homomorphism Valid: {zk['pedersen_homomorphism_valid']}"
    )
    print(f"    Scope: {zk['proof_scope']}")
    print()

    mag = GeomagneticTelemetryFilter.filter_telemetry(
        {
            "surface_intensity_min_uT": 22.1,
            "dipole_B0_uT": 29.7,
            "outside_volume_example": 0.5,
        }
    )
    print(f"[5. MAGNETIC FILTER]  Admitted Items: {list(mag['admitted_volume'].keys())}")
    print(f"    Residual Items: {list(mag['residual_volume'].keys())}")
    print()

    valid = ledger.verify_chain()
    checks = [
        verdict1 == "GRANT" and mask1 == 0x00,
        verdict2 == "REFUSE (Mask: 0x08)" and mask2 == 0x08,
        sturm["raw_sum"] == 658750 and sturm["reduced_sum"] == 0,
        sturm["hazard_20bit_detected"] is False,
        sturm["widened_21bit_passed"] is True,
        zk["lhs_gate"] == zk["rhs_gate"] == 165 and zk["quotient_t_z"] == 87,
        zk["gate_valid"] and zk["pedersen_homomorphism_valid"],
        set(mag["admitted_volume"]) == {"surface_intensity_min_uT", "dipole_B0_uT"},
        mag["residual_volume"]["outside_volume_example"]["residual"] is None,
        valid,
    ]
    print(
        f"[6. AUDIT LEDGER]     SHA-256 Chain Verification: "
        f"{'PASSED' if valid else 'FAILED'}"
    )
    print("=" * 80)
    return 0 if all(checks) else 1


if __name__ == "__main__":
    raise SystemExit(main())
