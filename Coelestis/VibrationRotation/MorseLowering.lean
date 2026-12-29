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
Catalogue id: VR-04. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

/-- The Morse lowering operator `A_α f = f' + (α - β e^{-x}) f`. -/
noncomputable def morseLower (α β : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => deriv f x + (α - β * Real.exp (-x)) * f x

private theorem morse_factor_hasDerivAt (α β x : ℝ) :
    HasDerivAt (fun y : ℝ => α - β * Real.exp (-y)) (β * Real.exp (-x)) x := by
  have hExp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-(Real.exp (-x))) x := by
    simpa using (hasDerivAt_id x).neg.exp
  simpa using (hExp.const_mul β).const_sub α

private theorem morse_lower_first_derivative (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x) +
      (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * φ x = E * φ x)
    (x : ℝ) :
    HasDerivAt (morseLower α β φ)
      ((α - β * Real.exp (-x)) * morseLower α β φ x - (E + α ^ 2) * φ x) x := by
  have hProd := (morse_factor_hasDerivAt α β x).mul (hDiff x).hasDerivAt
  convert (hDiff' x).hasDerivAt.add hProd using 1
  · rfl
  · dsimp [morseLower]
    linear_combination hEq x

/-- Lowering intertwines `H_α` with `H_{α-1}` at the same energy. -/
theorem morse_lower_intertwining (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * φ x = E * φ x) :
    Differentiable ℝ (morseLower α β φ) ∧ Differentiable ℝ (deriv (morseLower α β φ)) ∧
      ∀ x, -(deriv (deriv (morseLower α β φ)) x)
        + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x)) * morseLower α β φ x
          = E * morseLower α β φ x := by
  let ψ := morseLower α β φ
  let w (x : ℝ) := α - β * Real.exp (-x)
  let d (x : ℝ) := w x * ψ x - (E + α ^ 2) * φ x
  have hFirst (x : ℝ) : HasDerivAt ψ (d x) x :=
    morse_lower_first_derivative α β E φ hDiff hDiff' hEq x
  have hψ : Differentiable ℝ ψ := fun x => (hFirst x).differentiableAt
  have hDeriv : deriv ψ = d := funext fun x => (hFirst x).deriv
  have hSecond (x : ℝ) :
      HasDerivAt d
        (β * Real.exp (-x) * ψ x + w x * d x - (E + α ^ 2) * deriv φ x) x :=
    ((morse_factor_hasDerivAt α β x).mul (hFirst x)).sub
      (((hDiff x).hasDerivAt).const_mul (E + α ^ 2))
  refine ⟨hψ, ?_, ?_⟩
  · rw [hDeriv]
    exact fun x => (hSecond x).differentiableAt
  · intro x
    change -(deriv (deriv ψ) x) +
      (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α - 1) * Real.exp (-x)) * ψ x = E * ψ x
    rw [hDeriv, (hSecond x).deriv]
    dsimp [d, w, ψ, morseLower]
    ring

/-- Factorization `A_α† A_α = H_α + α²` on solutions. -/
theorem morse_raise_lower (α β E : ℝ) (φ : ℝ → ℝ)
    (hDiff : Differentiable ℝ φ) (hDiff' : Differentiable ℝ (deriv φ))
    (hEq : ∀ x, -(deriv (deriv φ) x)
      + (β ^ 2 * Real.exp (-x) ^ 2 - β * (2 * α + 1) * Real.exp (-x)) * φ x = E * φ x) (x : ℝ) :
    morseRaise α β (morseLower α β φ) x = (E + α ^ 2) * φ x := by
  unfold morseRaise
  rw [(morse_lower_first_derivative α β E φ hDiff hDiff' hEq x).deriv]
  ring

/-- The kernel of the lowering operator is spanned by the ground profile. -/
theorem morse_lower_eq_zero_iff (α β : ℝ) (φ : ℝ → ℝ) (hDiff : Differentiable ℝ φ) :
    (∀ x, morseLower α β φ x = 0) ↔ ∃ c : ℝ, ∀ x, φ x = c * morseLevel β 0 α x := by
  let ground := morseLevel β 0 α
  let w (x : ℝ) := α - β * Real.exp (-x)
  have hGround (x : ℝ) : HasDerivAt ground (-w x * ground x) x := by
    have hExp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-(Real.exp (-x))) x := by
      simpa using (hasDerivAt_id x).neg.exp
    have hArg := (((hasDerivAt_id x).const_mul (-α)).sub (hExp.const_mul β)).exp
    convert hArg using 1
    · funext y
      rfl
    · simp only [ground, morseLevel, w, id_eq, Pi.sub_apply]
      ring
  have hPositive (x : ℝ) : 0 < ground x := Real.exp_pos _
  constructor
  · intro hZero
    let ratio (x : ℝ) := φ x / ground x
    have hRatio (x : ℝ) : HasDerivAt ratio 0 x := by
      have hSlope : deriv φ x = -w x * φ x := by
        have h := hZero x
        dsimp [morseLower] at h
        dsimp [w]
        linarith only [h]
      have hPhi : HasDerivAt φ (-w x * φ x) x := hSlope ▸ (hDiff x).hasDerivAt
      convert hPhi.div (hGround x) (hPositive x).ne' using 1
      rw [show -w x * φ x * ground x - φ x * (-w x * ground x) = 0 by ring, zero_div]
    have hMono : Monotone ratio := monotone_of_deriv_nonneg
      (fun x => (hRatio x).differentiableAt) (fun x => by rw [(hRatio x).deriv])
    have hAnti : Antitone ratio := antitone_of_deriv_nonpos
      (fun x => (hRatio x).differentiableAt) (fun x => by rw [(hRatio x).deriv])
    refine ⟨ratio 0, fun x => ?_⟩
    have hConst : ratio x = ratio 0 := by
      rcases le_total x 0 with h | h
      · exact le_antisymm (hMono h) (hAnti h)
      · exact le_antisymm (hAnti h) (hMono h)
    exact (div_eq_iff (hPositive x).ne').mp hConst
  · rintro ⟨c, h⟩
    have hFun : φ = fun x => c * ground x := funext h
    intro x
    rw [hFun]
    unfold morseLower
    rw [((hGround x).const_mul c).deriv]
    dsimp [w]
    ring

end Coelestis.VibrationRotation
