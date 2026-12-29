/-
ResidualComplete.lean
Multi-dimensional Residual Admission Gate
Claimed ≤ Interior ⇔ Δ ≥ 0 (componentwise)
GRANT ⇔ mask = 0x00
Zero sorry · pure kernel (no native_decide)
Absorbed into Sovereign Mesh · Monsters Ink LLC
-/

namespace ResidualComplete

/-! ### Scalar Residual Gate -/

structure Interior where
  val : Int
  nonneg : 0 ≤ val

structure Claimed where
  val : Int
  nonneg : 0 ≤ val

def residual (I : Interior) (C : Claimed) : Int := I.val - C.val

inductive ScalarDecision where
  | admit 
  | refuse
  deriving DecidableEq, Repr

def scalarGate (I : Interior) (C : Claimed) : ScalarDecision :=
  if 0 ≤ residual I C then .admit else .refuse

theorem scalar_admit_iff (I : Interior) (C : Claimed) :
    scalarGate I C = .admit ↔ 0 ≤ residual I C := by
  constructor
  · intro h; unfold scalarGate at h; split at h <;> simp_all
  · intro h; unfold scalarGate; simp [h]

theorem scalar_admit_implies_le (I : Interior) (C : Claimed)
    (h : scalarGate I C = .admit) : C.val ≤ I.val := by
  have := (scalar_admit_iff I C).mp h
  dsimp [residual] at this
  omega

/-! ### Multi-dimensional Residual + Fault Mask -/

structure Dim where
  interior : Int
  claimed : Int
  nonneg_I : 0 ≤ interior
  nonneg_C : 0 ≤ claimed

def Dim.delta (d : Dim) : Int := d.interior - d.claimed
def Dim.ok (d : Dim) : Bool := decide (0 ≤ d.delta)

def Width : Nat := 8
abbrev ResidualVec := Fin Width → Dim

/-- Pure recursive accumulation of the 8-bit fault mask. -/
def faultMaskAux (v : ResidualVec) : Nat → UInt8
  | 0 => 0
  | n+1 =>
    let m := faultMaskAux v n
    if h : n < Width then
      let i : Fin Width := ⟨n, h⟩
      if (v i).ok then m else m ||| (1 <<< n.toUInt8)
    else m

def faultMask (v : ResidualVec) : UInt8 := faultMaskAux v Width
def isGrant (v : ResidualVec) : Bool := faultMask v == 0

inductive Decision where
  | grant
  | refuse (mask : UInt8)
  deriving DecidableEq, Repr

def decide (v : ResidualVec) : Decision :=
  let m := faultMask v
  if m == 0 then .grant else .refuse m

theorem grant_iff_mask_zero (v : ResidualVec) :
    decide v = .grant ↔ faultMask v = 0 := by
  unfold decide
  by_cases h : faultMask v = 0 <;> simp [h]

/--
Pure kernel proof: (1 : UInt8) <<< n ≠ 0 for every n < 8.
Uses kernel reduction without native_decide or trustCompiler.
-/
theorem one_shiftLeft_ne_zero (n : Nat) (hn : n < 8) :
    (1 : UInt8) <<< n.toUInt8 ≠ 0 := by
  match n, hn with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

/-- Core bitwise OR lemma: m ||| b = 0 ↔ m = 0 ∧ b = 0. -/
theorem or_ne_zero_of_right_ne_zero (m b : UInt8) (hb : b ≠ 0) :
    m ||| b ≠ 0 := by
  intro hz
  exact hb (UInt8.or_eq_zero_iff.mp hz).2

/-- Inductive characterization of zero fault mask. -/
private theorem faultMaskAux_succ (v : ResidualVec) (n : Nat) :
    faultMaskAux v (n + 1) =
      let m := faultMaskAux v n
      if h : n < Width then
        let i : Fin Width := ⟨n, h⟩
        if (v i).ok then m else m ||| (1 <<< n.toUInt8)
      else
        m :=
  rfl

theorem faultMaskAux_zero_iff (v : ResidualVec) (k : Nat) (hk : k ≤ Width) :
    faultMaskAux v k = 0 ↔ ∀ i : Fin Width, i.val < k → (v i).ok = true := by
  induction k with
  | zero =>
      simp [faultMaskAux]
  | succ n ih =>
      have hn : n < Width := by
        unfold Width at hk ⊢
        omega
      have ih' := ih (by unfold Width at hk ⊢; omega)
      rw [faultMaskAux_succ]
      simp only [hn, dif_pos]
      by_cases hok : (v ⟨n, hn⟩).ok = true
      · simp only [hok, if_true]
        constructor
        · intro hzero i hi
          by_cases h_eq : i.val = n
          · have hi_eq : i = ⟨n, hn⟩ := Fin.ext h_eq
            subst hi_eq
            exact hok
          · exact ih'.mp hzero i (by omega)
        · intro hall
          exact ih'.mpr (fun i hi => hall i (by omega))
      · have hok_false : (v ⟨n, hn⟩).ok = false := by
          cases h : (v ⟨n, hn⟩).ok with
          | false => rfl
          | true => exact absurd h hok
        simp only [hok_false, Bool.false_eq_true, if_false]
        constructor
        · intro hzero
          exact absurd hzero
            (or_ne_zero_of_right_ne_zero _ _
              (one_shiftLeft_ne_zero n (by unfold Width at hn; exact hn)))
        · intro hall
          exact absurd (hall ⟨n, hn⟩ (Nat.lt_succ_self n)) hok

theorem mask_zero_iff_all_ok (v : ResidualVec) :
    faultMask v = 0 ↔ ∀ i : Fin Width, (v i).ok = true := by
  simp [faultMask]
  have := faultMaskAux_zero_iff v Width (Nat.le_refl Width)
  constructor
  · intro h i; exact this.mp h i (by omega)
  · intro hall; exact this.mpr (fun i _ => hall i)

theorem grant_implies_all_ok (v : ResidualVec) (h : decide v = .grant) :
    ∀ i : Fin Width, (v i).ok = true := by
  have hm : faultMask v = 0 := (grant_iff_mask_zero v).mp h
  exact (mask_zero_iff_all_ok v).mp hm

/--
Vector Non-Compensation Theorem (Machine-Checked):
A GRANT decision implies that Δ_i = I_i - C_i ≥ 0 across all 8 dimensions.
-/
theorem grant_implies_all_nonneg (v : ResidualVec) (h : decide v = .grant) :
    ∀ i : Fin Width, 0 ≤ (v i).delta := by
  intro i
  have hok := grant_implies_all_ok v h i
  unfold Dim.ok at hok
  exact of_decide_eq_true hok

theorem refuse_mask_nonzero (v : ResidualVec) (m : UInt8)
    (h : decide v = .refuse m) : m ≠ 0 := by
  unfold decide at h
  by_cases hm : faultMask v = 0
  · simp [hm] at h
  · simp [hm] at h
    exact fun hz => hm (by rw [h, hz])

theorem no_cross_line_bailout (v : ResidualVec) (h : decide v = .grant) :
    ∀ i : Fin Width, (v i).ok = true :=
  grant_implies_all_ok v h

end ResidualComplete
