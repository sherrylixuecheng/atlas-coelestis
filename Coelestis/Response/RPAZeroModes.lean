import Coelestis.Response.RPAStability

/-!
# RS-09 · Zero modes and length-two chains of the finite real RPA matrix

For the actual RPA matrix with symmetric sum block and positive-definite
difference block, ordinary zero modes are controlled by the kernel of the
sum block. The generalized zero kernel stabilizes at the second power,
and every nonzero zero mode has a length-two lift. This includes the case
of a positive semidefinite sum block.

The proof uses the exact sum and difference coordinate action. Positivity
of the difference block forces the square-kernel condition to stabilize.
The lift is obtained using its inverse. The statement concerns the real
zero-frequency sector.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Sum of the excitation and de-excitation coordinates. -/
def rpaAmplitudeSum (u : m ⊕ m → ℝ) : m → ℝ := u ∘ Sum.inl + u ∘ Sum.inr

/-- Difference of the excitation and de-excitation coordinates. -/
def rpaAmplitudeDifference (u : m ⊕ m → ℝ) : m → ℝ := u ∘ Sum.inl - u ∘ Sum.inr

private lemma rpa_amplitude_coordinates_injective {u w : m ⊕ m → ℝ}
    (hs : rpaAmplitudeSum u = rpaAmplitudeSum w)
    (hd : rpaAmplitudeDifference u = rpaAmplitudeDifference w) : u = w := by
  funext j
  rcases j with i | i
  all_goals
    have h₁ := congrFun hs i
    have h₂ := congrFun hd i
    simp only [rpaAmplitudeSum, rpaAmplitudeDifference, Pi.add_apply, Pi.sub_apply,
      Function.comp_apply] at h₁ h₂
    linarith

private lemma rpa_vector_zero_iff (u : m ⊕ m → ℝ) :
    u = 0 ↔ rpaAmplitudeSum u = 0 ∧ rpaAmplitudeDifference u = 0 := by
  have hs : rpaAmplitudeSum (0 : m ⊕ m → ℝ) = 0 := by
    funext i
    simp [rpaAmplitudeSum]
  have hd : rpaAmplitudeDifference (0 : m ⊕ m → ℝ) = 0 := by
    funext i
    simp [rpaAmplitudeDifference]
  constructor
  · rintro rfl
    exact ⟨hs, hd⟩
  · rintro ⟨hs', hd'⟩
    exact rpa_amplitude_coordinates_injective (hs'.trans hs.symm) (hd'.trans hd.symm)

private lemma rpa_coordinates_mulVec (A B : Matrix m m ℝ) (u : m ⊕ m → ℝ) :
    rpaAmplitudeSum (QM.ManyBody.rpaMatrix A B *ᵥ u) =
        (A - B) *ᵥ rpaAmplitudeDifference u ∧
      rpaAmplitudeDifference (QM.ManyBody.rpaMatrix A B *ᵥ u) =
        (A + B) *ᵥ rpaAmplitudeSum u := by
  constructor <;> funext i <;>
    simp only [QM.ManyBody.rpaMatrix, Matrix.fromBlocks_mulVec, rpaAmplitudeSum,
      rpaAmplitudeDifference, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] <;> ring

private lemma rpa_zero_kernel (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (u : m ⊕ m → ℝ) :
    QM.ManyBody.rpaMatrix A B *ᵥ u = 0 ↔
      rpaAmplitudeDifference u = 0 ∧ (A + B) *ᵥ rpaAmplitudeSum u = 0 := by
  obtain ⟨hs, hd⟩ := rpa_coordinates_mulVec A B u
  rw [rpa_vector_zero_iff, hs, hd]
  refine and_congr_left' ?_
  constructor
  · intro h
    apply hS.mulVec_injective
    simpa only [Matrix.mulVec_zero] using h
  · intro h
    rw [h, Matrix.mulVec_zero]

private lemma rpa_sandwich_zero {P S : Matrix m m ℝ} (hP : P.IsSymm) (hS : S.PosDef)
    (x : m → ℝ) (h : P *ᵥ (S *ᵥ (P *ᵥ x)) = 0) : P *ᵥ x = 0 := by
  by_contra hn
  have hPositive : 0 < (P *ᵥ x) ⬝ᵥ (S *ᵥ (P *ᵥ x)) := by
    simpa only [star_trivial] using hS.dotProduct_mulVec_pos hn
  have hRow : x ᵥ* P = P *ᵥ x := by
    simpa only [hP.eq] using vecMul_transpose P x
  have hZero : (P *ᵥ x) ⬝ᵥ (S *ᵥ (P *ᵥ x)) = 0 := by
    calc
      _ = (x ᵥ* P) ⬝ᵥ (S *ᵥ (P *ᵥ x)) := by rw [hRow]
      _ = x ⬝ᵥ (P *ᵥ (S *ᵥ (P *ᵥ x))) := (dotProduct_mulVec x P _).symm
      _ = 0 := by rw [h, dotProduct_zero]
  exact hPositive.ne' hZero

/-- The real generalized zero kernel of the actual RPA operator stabilizes
at the square. Its first two kernels are given by the sum block. -/
theorem rpa_zero_generalized_kernels
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (hP : (A + B).IsSymm) :
    let R := QM.ManyBody.rpaMatrix A B
    (∀ u, R *ᵥ u = 0 ↔
      rpaAmplitudeDifference u = 0 ∧ (A + B) *ᵥ rpaAmplitudeSum u = 0) ∧
    (∀ u, (R ^ 2) *ᵥ u = 0 ↔
      (A + B) *ᵥ rpaAmplitudeSum u = 0 ∧
        (A + B) *ᵥ ((A - B) *ᵥ rpaAmplitudeDifference u) = 0) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ u, (R ^ n) *ᵥ u = 0 ↔ (R ^ 2) *ᵥ u = 0 := by
  dsimp only
  let R := QM.ManyBody.rpaMatrix A B
  let P := A + B
  let S := A - B
  have hCoords (u : m ⊕ m → ℝ) :
      rpaAmplitudeSum (R *ᵥ u) = S *ᵥ rpaAmplitudeDifference u ∧
        rpaAmplitudeDifference (R *ᵥ u) = P *ᵥ rpaAmplitudeSum u :=
    rpa_coordinates_mulVec A B u
  have hPowerTwo (u : m ⊕ m → ℝ) : (R ^ 2) *ᵥ u = 0 ↔
      P *ᵥ rpaAmplitudeSum u = 0 ∧ P *ᵥ (S *ᵥ rpaAmplitudeDifference u) = 0 := by
    rw [pow_two, ← Matrix.mulVec_mulVec, rpa_vector_zero_iff,
      (hCoords (R *ᵥ u)).1, (hCoords (R *ᵥ u)).2, (hCoords u).1, (hCoords u).2]
    refine and_congr_left' ?_
    constructor
    · intro h
      apply hS.mulVec_injective
      simpa only [Matrix.mulVec_zero] using h
    · intro h
      rw [h, Matrix.mulVec_zero]
  have hAdvance (u : m ⊕ m → ℝ) : (R ^ 2) *ᵥ (R *ᵥ u) = 0 ↔ (R ^ 2) *ᵥ u = 0 := by
    rw [hPowerTwo, hPowerTwo, (hCoords u).1, (hCoords u).2]
    constructor
    · rintro ⟨hd, hs⟩
      exact ⟨rpa_sandwich_zero hP hS _ hs, hd⟩
    · rintro ⟨hs, hd⟩
      exact ⟨hd, by rw [hs, Matrix.mulVec_zero, Matrix.mulVec_zero]⟩
  have hAll (k : ℕ) : ∀ u : m ⊕ m → ℝ, (R ^ (k + 2)) *ᵥ u = 0 ↔ (R ^ 2) *ᵥ u = 0 := by
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [Nat.succ_add, pow_succ, ← Matrix.mulVec_mulVec, ih, hAdvance]
  refine ⟨rpa_zero_kernel A B hS, hPowerTwo, ?_⟩
  intro n hn u
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [Nat.add_comm] using hAll k u


/-- Inverting the difference block gives an explicit generalized lift of
every nonzero real eigenvector at zero. -/
theorem rpa_zero_mode_length_two_lift
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (u : m ⊕ m → ℝ)
    (hZero : QM.ManyBody.rpaMatrix A B *ᵥ u = 0) (hNonzero : u ≠ 0) :
    let w := (A - B)⁻¹ *ᵥ rpaAmplitudeSum u
    let v := Sum.elim (fun i => w i / 2) (fun i => -(w i / 2))
    QM.ManyBody.rpaMatrix A B *ᵥ v = u ∧
      (QM.ManyBody.rpaMatrix A B ^ 2) *ᵥ v = 0 ∧ v ≠ 0 := by
  dsimp only
  let R := QM.ManyBody.rpaMatrix A B
  let S := A - B
  let w := S⁻¹ *ᵥ rpaAmplitudeSum u
  let v : m ⊕ m → ℝ := Sum.elim (fun i => w i / 2) (fun i => -(w i / 2))
  change R *ᵥ v = u ∧ (R ^ 2) *ᵥ v = 0 ∧ v ≠ 0
  have hDiffZero := ((rpa_zero_kernel A B hS u).mp hZero).1
  have hSumLift : rpaAmplitudeSum v = 0 := by
    funext i
    simp [v, rpaAmplitudeSum]
  have hDiffLift : rpaAmplitudeDifference v = w := by
    funext i
    change (w i / 2) - -(w i / 2) = w i
    ring
  have hDet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hR : R *ᵥ v = u := by
    apply rpa_amplitude_coordinates_injective
    · rw [(rpa_coordinates_mulVec A B v).1, hDiffLift]
      change S *ᵥ (S⁻¹ *ᵥ rpaAmplitudeSum u) = rpaAmplitudeSum u
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hDet, Matrix.one_mulVec]
    · rw [(rpa_coordinates_mulVec A B v).2, hSumLift, Matrix.mulVec_zero, hDiffZero]
  refine ⟨hR, ?_, ?_⟩
  · rw [pow_two, ← Matrix.mulVec_mulVec, hR, hZero]
  · intro hv
    rw [hv, Matrix.mulVec_zero] at hR
    exact hNonzero hR.symm


end Coelestis.Response
