/-
ResidualKernel_automated.lean
Repository: snowphamtom/muse-push-live/residual/
Monsters Ink LLC — Master Solvency Architecture

Core-Lean formalization of the non-compensating eight-axis admission gate.
This file intentionally has no Mathlib import: the target repository has no
Mathlib dependency or Lake configuration, so the kernel must check with a
standard Lean toolchain. It contains no `sorry`, no declared axiom, and no
`native_decide`.
-/

namespace ResidualKernel

structure Interior where
  val : Int
  nonneg : 0 ≤ val

structure Claimed where
  val : Int
  nonneg : 0 ≤ val

/-- Positive part of `claimed - interior`; zero exactly when the claim fits. -/
def residual (I : Interior) (C : Claimed) : Int :=
  if I.val ≥ C.val then 0 else C.val - I.val

inductive ScalarDecision where
  | admit
  | refuse
  deriving DecidableEq, Repr

def scalarGate (I : Interior) (C : Claimed) : ScalarDecision :=
  if 0 ≤ (I.val - C.val) then .admit else .refuse

theorem scalar_admit_iff (I : Interior) (C : Claimed) :
    scalarGate I C = .admit ↔ 0 ≤ (I.val - C.val) := by
  unfold scalarGate
  by_cases h : 0 ≤ (I.val - C.val) <;> simp_all

theorem residual_eq_zero_iff (I : Interior) (C : Claimed) :
    residual I C = 0 ↔ C.val ≤ I.val := by
  unfold residual
  by_cases h : I.val ≥ C.val <;> simp [h] <;> omega

structure Dim where
  interior : Int
  claimed : Int
  nonneg_I : 0 ≤ interior
  nonneg_C : 0 ≤ claimed

def Dim.delta (d : Dim) : Int := d.interior - d.claimed

def Dim.ok (d : Dim) : Bool := decide (0 ≤ d.delta)

def Width : Nat := 8

abbrev ResidualVec := Fin Width → Dim

/--
Fault mask over the first `k` axes. Bit `i` is set exactly when axis `i`
has negative headroom. The public `faultMask` below fixes `k = Width`.
-/
def faultMaskAux (v : ResidualVec) : Nat → UInt8
  | 0 => 0
  | n + 1 =>
      let m := faultMaskAux v n
      if h : n < Width then
        let i : Fin Width := ⟨n, h⟩
        if (v i).ok then m else m ||| (1 <<< n.toUInt8)
      else
        m

def faultMask (v : ResidualVec) : UInt8 := faultMaskAux v Width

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

theorem refuse_mask_ne_zero {v : ResidualVec} {mask : UInt8}
    (h : decide v = .refuse mask) : mask ≠ 0 ∧ mask = faultMask v := by
  unfold decide at h
  by_cases hm : faultMask v = 0
  · simp [hm] at h
  · simp [hm] at h
    exact ⟨by simpa [← h] using hm, h.symm⟩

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

theorem or_ne_zero_of_right_ne_zero (m b : UInt8) (hb : b ≠ 0) :
    m ||| b ≠ 0 := by
  intro hz
  exact hb (UInt8.or_eq_zero_iff.mp hz).2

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
  unfold faultMask
  constructor
  · intro h i
    exact (faultMaskAux_zero_iff v Width (Nat.le_refl Width)).mp h i i.isLt
  · intro hall
    exact (faultMaskAux_zero_iff v Width (Nat.le_refl Width)).mpr
      (fun i _ => hall i)

theorem grant_iff_all_nonneg (v : ResidualVec) :
    decide v = .grant ↔ ∀ i : Fin Width, 0 ≤ (v i).delta := by
  constructor
  · intro h i
    have hm : faultMask v = 0 := (grant_iff_mask_zero v).mp h
    have hok := (mask_zero_iff_all_ok v).mp hm i
    unfold Dim.ok at hok
    exact of_decide_eq_true hok
  · intro hall
    apply (grant_iff_mask_zero v).mpr
    apply (mask_zero_iff_all_ok v).mpr
    intro i
    unfold Dim.ok
    exact decide_eq_true (hall i)

theorem grant_implies_all_nonneg (v : ResidualVec) (h : decide v = .grant) :
    ∀ i : Fin Width, 0 ≤ (v i).delta :=
  (grant_iff_all_nonneg v).mp h

theorem all_nonneg_implies_grant (v : ResidualVec)
    (h : ∀ i : Fin Width, 0 ≤ (v i).delta) : decide v = .grant :=
  (grant_iff_all_nonneg v).mpr h

/-
Compatibility namespace for the scalar API previously published at this path.
The eight-axis gate above is the current kernel; these definitions preserve
the earlier names and meanings without colliding with `residual` above.
-/
namespace Legacy

def residual (claimed interior : Int) : Int :=
  max 0 (claimed - interior)

def admit (claimed interior : Int) (mask : Nat) : Bool :=
  (mask == 0) && (claimed ≤ interior)

theorem admit_equiv (claimed interior : Int) (mask : Nat) :
    admit claimed interior mask =
      ((residual claimed interior == 0) && (mask == 0)) := by
  unfold admit residual
  by_cases h : claimed ≤ interior <;> simp [h] <;> omega

theorem residual_nonneg (c i : Int) : 0 ≤ residual c i := by
  unfold residual
  omega

theorem admit_iff_residual_zero (c i : Int) (m : Nat) :
    admit c i m = true ↔ m = 0 ∧ residual c i = 0 := by
  unfold admit residual
  by_cases hm : m = 0 <;> by_cases h : c ≤ i <;> simp [hm, h] <;> omega

structure DualResidual where
  a_claimed : Int
  a_interior : Int
  b_claimed : Int
  b_interior : Int

def DualResidual.admit (d : DualResidual) (mask : Nat) : Bool :=
  (Legacy.admit d.a_claimed d.a_interior mask) &&
  (Legacy.admit d.b_claimed d.b_interior mask)

theorem dual_admit_iff (d : DualResidual) (m : Nat) :
    DualResidual.admit d m = true ↔
      Legacy.admit d.a_claimed d.a_interior m = true ∧
      Legacy.admit d.b_claimed d.b_interior m = true := by
  unfold DualResidual.admit
  simp

example : admit 15 15 0 = true := by decide
example : admit 22 15 0 = false := by decide
example : residual 22 15 = 7 := by decide
example : DualResidual.admit ⟨20, 10, 5, 5⟩ 0 = false := by decide
example : DualResidual.admit ⟨5, 10, 5, 10⟩ 0 = true := by decide

theorem residual_zero_iff (c i : Int) : residual c i = 0 ↔ c ≤ i := by
  unfold residual
  by_cases h : c ≤ i <;> simp [h] <;> omega

theorem admit_requires_empty_mask (c i : Int) (m : Nat) :
    admit c i m = true → m = 0 := by
  intro h
  exact (admit_iff_residual_zero c i m).mp h |>.1

theorem admit_requires_no_residual (c i : Int) (m : Nat) :
    admit c i m = true → residual c i = 0 := by
  intro h
  exact (admit_iff_residual_zero c i m).mp h |>.2

end Legacy

end ResidualKernel
