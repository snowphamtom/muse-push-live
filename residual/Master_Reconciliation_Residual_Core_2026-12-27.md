# Residual Core Canonical
## Measured Closures Only
**Date:** 2026-12-27  
**Status:** Partial. Residual remains on unexpanded items.  
**Rule:** Claimed ≤ Interior. No invented proofs.

## Closed

### Residual Admission Kernel (Lean 4, zero sorry)
Source: Snow book writing. Machine-checked, lake build exit 0.

def residual (claimed interior : Int) : Int := max 0 (claimed - interior)
def admit (claimed interior : Int) (mask : Nat) : Bool := (mask == 0) && (claimed ≤ interior)
theorem admit_equiv ... := by rfl

Dual-axis non-compensation by conjunction. Residual = 0.

### F₆₄ Codec Refusal (measured)
Source: MASTER_DOCUMENT_2026-10-22.md §3.2.  
0 accepted pairs, 0 accepted triples (69,184 of 69,184 refused) under Models A/A+/B. Residual on refusal = 0.

### Fully Closed GF(2⁷) Set (measured)
Source: MASTER_DOCUMENT_2026-10-22.md §3.4.  
69,184 of 69,184 triple syndromes distinct. 0 misrepairs under Models A/A+/B. Residual = 0.

### Kimberling Injectivity (proved)
Source: MASTER_DOCUMENT_2026-10-22.md §4.4.  
Row-Triple Theorem. 30 of 30 values located and forward-traced. Injectivity residual = 0.  
Surjectivity remains open.

## Still Residual
- Lock 0x48A7 geometric derivation
- Triadic fixed point formal expansion
- Crown Suture (axioms, does not compile as shipped)
- Kuramoto r=0.639
- E8
- GeometricReflection.lean (contains sorry)
- Fold framing formal
- Obsidian vault location (RESIDUAL, not quantified)

No new residual introduced.
