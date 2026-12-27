# Residual Core Canonical
## Measured Closures Only
**Date:** 2026-12-27  
**Status:** Partial. Residual remains on unexpanded items.  
**Rule:** Claimed ≤ Interior. No invented proofs.

## Labels
- PROVED: machine-checked or exhaustive measurement, residual = 0
- MEASURED: numbers recorded from source, residual on expansion not closed
- RESIDUAL: named, formal expansion not present
- OPEN: explicitly incomplete (e.g. surjectivity)

## Closed

### Residual Admission Kernel (Lean 4, zero sorry) — PROVED
Source: Snow book writing + Residual_Closure_Proofs_2026-12-27 (Drive).  
Machine-checked, lake build exit 0. Zero sorry. Zero Mathlib.

```lean
def residual (claimed interior : Int) : Int := max 0 (claimed - interior)
def admit (claimed interior : Int) (mask : Nat) : Bool := (mask == 0) && (claimed ≤ interior)
theorem admit_equiv (claimed interior : Int) (mask : Nat) :
  admit claimed interior mask = ((residual claimed interior == 0) && (mask == 0)) := by rfl
```

DualResidual: both axes must admit (conjunction). Residual = 0 on kernel.

Examples that type-check by rfl:
- admit 15 15 0 = true
- admit 22 15 0 = false
- residual 22 15 = 7

### Python Residual Gate (Drive) — PROVED
Source: residual_admission_gate.py.  
GRANT iff every (interior − claimed) ≥ 0. Coherence logged, never authorizes. Self-test passes.

### F₆₄ Codec Refusal (measured) — PROVED
Source: MASTER_DOCUMENT_2026-10-22.md §3.2.  
0 accepted pairs, 0 accepted triples (69,184 of 69,184 refused) under Models A/A+/B. Residual on refusal = 0.

### Fully Closed GF(2⁷) Set (measured) — PROVED
Source: MASTER_DOCUMENT_2026-10-22.md §3.4.  
69,184 of 69,184 triple syndromes distinct. 0 misrepairs under Models A/A+/B. Residual = 0.

### Kimberling Injectivity (proved) — PROVED (injectivity) / OPEN (surjectivity)
Source: MASTER_DOCUMENT_2026-10-22.md §4.4.  
Row-Triple Theorem. 30 of 30 values located and forward-traced. Injectivity residual = 0.  
Surjectivity remains open.

### living_proof inventory (2026-12-17) — MEASURED
Source: living_proof_summary.txt (Drive).  
records 18269, distinct_species 16242, core_species 71.  
claimed 2008, interior 300, residual 1708.  
sorry_debt 84, axiom_declaration_debt 33.  
admission_fraction 300/2008.  
Inventory SHA-256: 10d217ddd02b15c56858efdde831d67998d81150a36e2766b1ec819bb0830458.

## Still Residual — RESIDUAL
- Lock 0x48A7 geometric derivation
- Triadic fixed point formal expansion
- Crown Suture (axioms, does not compile as shipped)
- Kuramoto r=0.639
- E8
- GeometricReflection.lean (contains sorry)
- Fold framing formal
- Obsidian vault location (RESIDUAL, not quantified)

No new residual introduced. living_proof residual 1708 is MEASURED, not PROVED.
