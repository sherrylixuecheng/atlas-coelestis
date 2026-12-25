import Coelestis.VibrationRotation.WatsonPseudopotential
import CoelestisTest.VibrationRotation.WatsonPseudopotentialAlgebra

/-!
# Tests for VR-13 · Watson's pseudopotential

1. **Non-vacuity.** The planar triatomic of the classical tests satisfies every hypothesis of
   `watson_pseudopotential`: completeness and the Eckart data (from the classical tests),
   `Σ m = 1/2 ≠ 0`, `det I_e = 1/8 > 0`, and `det I''(0) = det I_e ≠ 0`.
2. **Known answer.** At the reference geometry `μ = I_e⁻¹ = [[6, 2, 0], [2, 2, 0], [0, 0, 1]]`,
   so `Σ_a μ_aa = 9` and the ordering potential is `U(0) = −(9/8) ħ²`.
3. **Known answer for the derivative kit.** `d/dt (1 + t · 2·1)⁻¹ = −2·1` at `t = 0`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation.WatsonPseudopotentialTest

open Matrix Coelestis.VibrationRotation Coelestis.VibrationRotation.WatsonClassicalTest
  Coelestis.VibrationRotation.WatsonSumRulesTest
  Coelestis.VibrationRotation.WatsonPseudopotentialAlgebraTest

theorem tri_det_pos : 0 < (inertiaTensor triMass triRef).det := by
  rw [tri_inertiaTensor, det_fin_three]
  norm_num

theorem tri_det_zero : (watsonHalfInertia triMass triRef triMode 0).det ≠ 0 := by
  rw [tri_watsonHalfInertia_zero]; exact tri_inertia_det

theorem tri_inertia_inv :
    (inertiaTensor triMass triRef)⁻¹ = !![6, 2, 0; 2, 2, 0; 0, 0, 1] := by
  rw [tri_inertiaTensor]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Non-vacuity: Watson's pseudopotential theorem applies to the triatomic at `Q = 0`. -/
example (ħ : ℝ) :
    orderingPotential ħ (zetaComplex triMass triMode) modeCoord modeDeriv
        (reciprocalInertiaFn triMass triRef triMode) (darlingDennisonFn triMass triRef triMode)
        (darlingDennisonFn triMass triRef triMode)⁻¹ 0 =
      -((ħ : ℂ) ^ 2 / 8) * ∑ i, reciprocalInertiaFn triMass triRef triMode i i 0 :=
  watson_pseudopotential triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart tri_span
    tri_det_pos tri_mass_ne_zero ħ 0 tri_det_zero

/-- Known answer: `U(0) = −(9/8) ħ²` for the triatomic. -/
example (ħ : ℝ) :
    orderingPotential ħ (zetaComplex triMass triMode) modeCoord modeDeriv
        (reciprocalInertiaFn triMass triRef triMode) (darlingDennisonFn triMass triRef triMode)
        (darlingDennisonFn triMass triRef triMode)⁻¹ 0 = -(9 / 8 : ℂ) * (ħ : ℂ) ^ 2 := by
  rw [watson_pseudopotential triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart
    tri_span tri_det_pos tri_mass_ne_zero ħ 0 tri_det_zero]
  have hμ : (effectiveInertia triMass triRef triMode 0)⁻¹ = !![6, 2, 0; 2, 2, 0; 0, 0, 1] := by
    rw [reciprocalInertia_eq triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart
      tri_span tri_inertia_det, tri_watsonHalfInertia_zero,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr tri_inertia_det), Matrix.one_mul,
      tri_inertia_inv]
  simp only [reciprocalInertiaFn, hμ, Fin.sum_univ_three]
  simp
  ring

/-- Known answer for the inverse-derivative kit: `d/dt (1 + 2t)⁻¹ = −2` on the diagonal. -/
example : HasDerivAt (fun t : ℝ => ((1 : Matrix (Fin 3) (Fin 3) ℝ) + t • (2 : ℝ) • 1)⁻¹ 0 0)
    (-2) 0 := by
  have h := hasDerivAt_inv_line (1 : Matrix (Fin 3) (Fin 3) ℝ) ((2 : ℝ) • 1) (by simp) 0 0
  simpa using h

end Coelestis.VibrationRotation.WatsonPseudopotentialTest
