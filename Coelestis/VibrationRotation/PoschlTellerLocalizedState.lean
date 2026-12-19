import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Elementary localized mode of the first Pöschl–Teller well (VR-18)

For the integer depth N = 1, the reciprocal hyperbolic cosine has an explicit
negative energy in the scalar stationary Schrödinger equation. We verify its
pointwise equation, its nonzero amplitude at the well centre, and its decay
at spatial infinity.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

/-- The sech profile solves the stationary Schrödinger equation for N = 1. -/
theorem poschl_teller_sech_eigenfunction (κ x : ℝ) :
    let ψ := fun t : ℝ => (Real.cosh (κ * t))⁻¹
    (-(deriv (deriv ψ) x)) - (2 * κ ^ 2 * (ψ x) ^ 2) * ψ x = -κ ^ 2 * ψ x := by
  let ψ := fun t : ℝ => (Real.cosh (κ * t))⁻¹
  let D := fun t : ℝ => -(κ * Real.sinh (κ * t)) / Real.cosh (κ * t) ^ 2
  have hC (t : ℝ) : HasDerivAt (fun u : ℝ => Real.cosh (κ * u))
      (κ * Real.sinh (κ * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_cosh (κ * t)).comp t ((hasDerivAt_id' t).const_mul κ))
  have hS : HasDerivAt (fun u : ℝ => Real.sinh (κ * u))
      (κ * Real.cosh (κ * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_sinh (κ * x)).comp x ((hasDerivAt_id' x).const_mul κ))
  have hD (t : ℝ) : HasDerivAt ψ (D t) t :=
    (hC t).inv (Real.cosh_pos _).ne'
  change (-(deriv (deriv ψ) x)) - (2 * κ ^ 2 * (ψ x) ^ 2) * ψ x = -κ ^ 2 * ψ x
  rw [show deriv ψ = D from funext fun t => (hD t).deriv]
  have h := ((hS.const_mul κ).fun_neg).div ((hC x).pow 2) (pow_ne_zero 2 (Real.cosh_pos _).ne')
  rw [show deriv D x = _ from h.deriv]
  dsimp [ψ]
  field_simp [(Real.cosh_pos (κ * x)).ne']
  linear_combination (2 * κ ^ 2) * Real.cosh_sq_sub_sinh_sq (κ * x)

/-- At positive inverse length the explicit profile is nonzero and decays on both sides. -/
theorem poschl_teller_sech_decay {κ : ℝ} (hκ : 0 < κ) :
    let ψ := fun t : ℝ => (Real.cosh (κ * t))⁻¹
    ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0) := by
  have hPos : Tendsto (fun t : ℝ => Real.exp (κ * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
  have hNeg : Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atBot atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa [neg_mul] using tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ)
  have hCoshTop : Tendsto (fun t : ℝ => Real.cosh (κ * t)) atTop atTop := by
    apply tendsto_atTop_mono (fun t => ?_) (hPos.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(κ * t))]
  have hCoshBot : Tendsto (fun t : ℝ => Real.cosh (κ * t)) atBot atTop := by
    apply tendsto_atTop_mono (fun t => ?_) (hNeg.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (κ * t)]
  exact ⟨by simp, tendsto_inv_atTop_zero.comp hCoshTop, tendsto_inv_atTop_zero.comp hCoshBot⟩

end Coelestis.VibrationRotation
