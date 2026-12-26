import Coelestis.VibrationRotation.MorseBoundStates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Lowering operator of the Morse ladder (VR-04)

Theory: for `H_α = -d²/dx² + β² e^{-2x} - β (2α + 1) e^{-x}` the operator
`A_α f = f' + (α - β e^{-x}) f` sends solutions of `H_α φ = E φ` to solutions of
`H_{α-1} ψ = E ψ`, and `A_α† A_α = H_α + α²`. A solution killed by `A_α` is a multiple of the
ground profile; every other solution is recovered from its image.
Assumptions: twice differentiable real solutions on the whole line.
Proof sketch: differentiate once more using the equation; for the kernel, multiply by the
integrating factor.
Not covered: that `A_α` preserves square integrability, which is the remaining analytic step in
the classification of all bound states.
Catalogue id: VR-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

/-- The Morse lowering operator `A_α f = f' + (α - β e^{-x}) f`. -/
noncomputable def morseLower (α β : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => deriv f x + (α - β * Real.exp (-x)) * f x

private lemma hasDerivAt_exp_neg_lower (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_neg x).exp

private lemma morseLower_hasDerivAt (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * φ x = E * φ x) (x : ℝ) :
    HasDerivAt (morseLower α β φ)
      ((β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x) - E) * φ x
        + β * Real.exp (-x) * φ x + (α - β * Real.exp (-x)) * deriv φ x) x := by
  have h1 : HasDerivAt φ (deriv φ x) x := (hDiff x).hasDerivAt
  have h2 : HasDerivAt (deriv φ)
      ((β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x) - E) * φ x) x := by
    refine (hDiff' x).hasDerivAt.congr_deriv ?_
    linear_combination (-1 : ℝ) * hEq x
  have hW : HasDerivAt (fun y : ℝ => α - β * Real.exp (-y)) (β * Real.exp (-x)) x :=
    (((hasDerivAt_exp_neg_lower x).const_mul β).const_sub α).congr_deriv (by ring)
  exact (h2.add (hW.mul h1)).congr_deriv (by ring)

/-- Lowering intertwines `H_α` with `H_{α-1}` at the same energy. -/
theorem morse_lower_intertwining (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * φ x = E * φ x) :
    Differentiable ℝ (morseLower α β φ) ∧ Differentiable ℝ (deriv (morseLower α β φ)) ∧
      ∀ x, -(deriv (deriv (morseLower α β φ)) x)
        + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x)) * morseLower α β φ x
          = E * morseLower α β φ x := by
  have hU := hasDerivAt_exp_neg_lower
  have h1 : ∀ x, HasDerivAt φ (deriv φ x) x := fun x => (hDiff x).hasDerivAt
  have h2 : ∀ x, HasDerivAt (deriv φ)
      ((β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x) - E) * φ x) x := by
    intro x
    refine (hDiff' x).hasDerivAt.congr_deriv ?_
    linear_combination (-1 : ℝ) * hEq x
  have hV : ∀ x, HasDerivAt
      (fun y : ℝ => β ^ 2 * Real.exp (-y) ^ 2 - β * (2 * α + 1) * Real.exp (-y) - E)
      (-(2 * β ^ 2 * Real.exp (-x) ^ 2) + β * (2 * α + 1) * Real.exp (-x)) x := by
    intro x
    refine ((((hU x).fun_pow 2).const_mul (β ^ 2)).sub
      ((hU x).const_mul (β * (2 * α + 1)))).sub_const E |>.congr_deriv ?_
    ring
  have hW : ∀ x, HasDerivAt (fun y : ℝ => α - β * Real.exp (-y)) (β * Real.exp (-x)) x :=
    fun x => (((hU x).const_mul β).const_sub α).congr_deriv (by ring)
  have hψ := morseLower_hasDerivAt α β E φ hDiff hDiff' hEq
  have hdψ : deriv (morseLower α β φ) = fun x =>
      (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x) - E) * φ x
        + β * Real.exp (-x) * φ x + (α - β * Real.exp (-x)) * deriv φ x :=
    funext fun x => (hψ x).deriv
  have hD : ∀ x, HasDerivAt (deriv (morseLower α β φ)) _ x := fun x => by
    rw [hdψ]
    exact (((hV x).mul (h1 x)).add (((hU x).const_mul β).mul (h1 x))).add
      ((hW x).mul (h2 x))
  refine ⟨fun x => (hψ x).differentiableAt, fun x => (hD x).differentiableAt, fun x => ?_⟩
  rw [(hD x).deriv]
  simp only [morseLower]
  ring

/-- Factorization `A_α† A_α = H_α + α²` on solutions. -/
theorem morse_raise_lower (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * φ x = E * φ x) (x : ℝ) :
    morseRaise α β (morseLower α β φ) x = (E + α ^ 2) * φ x := by
  unfold morseRaise
  rw [(morseLower_hasDerivAt α β E φ hDiff hDiff' hEq x).deriv]
  unfold morseLower
  ring

/-- The kernel of the lowering operator is spanned by the ground profile. -/
theorem morse_lower_eq_zero_iff (α β : ℝ) (φ : ℝ → ℝ) (hDiff : Differentiable ℝ φ) :
    (∀ x, morseLower α β φ x = 0) ↔ ∃ c : ℝ, ∀ x, φ x = c * morseLevel β 0 α x := by
  have hLin (x : ℝ) : HasDerivAt (fun y : ℝ => α * y + β * Real.exp (-y))
      (α - β * Real.exp (-x)) x :=
    (((hasDerivAt_id' x).const_mul α).add
      ((hasDerivAt_exp_neg_lower x).const_mul β)).congr_deriv (by ring)
  constructor
  · intro hKernel
    have hProduct (x : ℝ) : HasDerivAt
        (fun y : ℝ => φ y * Real.exp (α * y + β * Real.exp (-y))) 0 x := by
      refine ((hDiff x).hasDerivAt.mul (hLin x).exp).congr_deriv ?_
      have h := hKernel x
      unfold morseLower at h
      linear_combination Real.exp (α * x + β * Real.exp (-x)) * h
    refine ⟨φ 0 * Real.exp (α * 0 + β * Real.exp (-0)), fun x => ?_⟩
    have hConst : φ x * Real.exp (α * x + β * Real.exp (-x)) =
        φ 0 * Real.exp (α * 0 + β * Real.exp (-0)) :=
      is_const_of_deriv_eq_zero (fun y => (hProduct y).differentiableAt)
      (fun y => (hProduct y).deriv) x 0
    have hCancel : Real.exp (α * x + β * Real.exp (-x)) *
        Real.exp (-α * x - β * Real.exp (-x)) = 1 := by
      rw [← Real.exp_add]
      have hZero : α * x + β * Real.exp (-x) + (-α * x - β * Real.exp (-x)) = 0 := by ring
      rw [hZero, Real.exp_zero]
    change φ x = φ 0 * Real.exp (α * 0 + β * Real.exp (-0)) *
      Real.exp (-α * x - β * Real.exp (-x))
    rw [← hConst]
    linear_combination (-φ x) * hCancel
  · rintro ⟨c, hc⟩ x
    have hφ : φ = fun y => c * Real.exp (-α * y - β * Real.exp (-y)) := funext hc
    have hNeg : HasDerivAt (fun y : ℝ => -α * y - β * Real.exp (-y))
        (-α + β * Real.exp (-x)) x :=
      (((hasDerivAt_id' x).const_mul (-α)).sub
        ((hasDerivAt_exp_neg_lower x).const_mul β)).congr_deriv (by ring)
    unfold morseLower
    rw [hφ, (hNeg.exp.const_mul c).deriv]
    ring

end Coelestis.VibrationRotation
