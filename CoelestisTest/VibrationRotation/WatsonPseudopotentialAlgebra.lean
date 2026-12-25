import Coelestis.VibrationRotation.WatsonPseudopotentialAlgebra
import CoelestisTest.VibrationRotation.WatsonSumRules

/-!
# Tests for VR-13 · Algebra of Watson's pseudopotential

1. **Non-vacuity.** The planar triatomic of the classical tests (complete set of three in-plane
   modes) satisfies every hypothesis of the Coriolis action `coriolis_modeInertia_sum`, of the
   tensor sum rule `modeInertia_sum_rule` and, at `Q = 0` (where `I'' = I_e`), of
   `watson_pseudopotential_pointwise`.
2. **Known answers.** For the triatomic, `S = [[3/4, 1/4, 0], [1/4, 1/4, 0], [0, 0, 0]]` and
   `I_e = tr S − S = [[1/4, −1/4, 0], [−1/4, 3/4, 0], [0, 0, 1]]` (computed from the definitions);
   `[e_z]× e_x = e_y`; and `ω(1) = axial(I_e − I_e) = 0`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation.WatsonPseudopotentialAlgebraTest

open Matrix Coelestis.VibrationRotation Coelestis.VibrationRotation.WatsonClassicalTest
  Coelestis.VibrationRotation.WatsonSumRulesTest

/-- Non-vacuity of the Coriolis action on the inertia derivatives. -/
example (Q : Fin 3 → ℝ) (b : Fin 3) :
    ∑ l, (∑ k, coriolisZeta triMass triMode k l b * Q k) • modeInertia triMass triRef triMode l =
      rotDir (inertiaTensor triMass triRef) (inertiaTensor triMass triRef)⁻¹ b
        (watsonHalfInertia triMass triRef triMode Q - inertiaTensor triMass triRef) :=
  coriolis_modeInertia_sum triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart tri_span
    tri_inertia_det tri_mass_ne_zero Q b

/-- Non-vacuity of the pointwise identity at the reference geometry. -/
example :
    ∑ i, ∑ j, ((inertiaTensor triMass triRef)⁻¹ * inertiaTensor triMass triRef *
          (inertiaTensor triMass triRef)⁻¹) i j *
        (∑ l, (∑ k, coriolisZeta triMass triMode k l i * (0 : Fin 3 → ℝ) k) *
          (-(1 / 2 : ℝ) * ((inertiaTensor triMass triRef)⁻¹ *
            modeInertia triMass triRef triMode l).trace)) *
        (∑ l, (∑ k, coriolisZeta triMass triMode k l j * (0 : Fin 3 → ℝ) k) *
          (-(1 / 2 : ℝ) * ((inertiaTensor triMass triRef)⁻¹ *
            modeInertia triMass triRef triMode l).trace)) -
      ∑ i, ∑ l, (∑ k, coriolisZeta triMass triMode k l i * (0 : Fin 3 → ℝ) k) *
        omegaVariation (inertiaTensor triMass triRef) (inertiaTensor triMass triRef)⁻¹ i
          (-((inertiaTensor triMass triRef)⁻¹ * modeInertia triMass triRef triMode l *
            (inertiaTensor triMass triRef)⁻¹)) +
      ∑ k, ((-(1 / 2 : ℝ) * ((inertiaTensor triMass triRef)⁻¹ *
          modeInertia triMass triRef triMode k).trace) ^ 2 -
        (1 / 2) * ((inertiaTensor triMass triRef)⁻¹ * modeInertia triMass triRef triMode k *
          (inertiaTensor triMass triRef)⁻¹ * modeInertia triMass triRef triMode k).trace) =
      -(1 / 4) * ((inertiaTensor triMass triRef)⁻¹ * inertiaTensor triMass triRef *
        (inertiaTensor triMass triRef)⁻¹).trace := by
  have hU := isUnit_iff_ne_zero.mpr tri_inertia_det
  have hRot := fun i => coriolis_modeInertia_sum triMass triRef triMode tri_com tri_trans
    tri_ortho tri_eckart tri_span tri_inertia_det tri_mass_ne_zero 0 i
  rw [tri_watsonHalfInertia_zero] at hRot
  exact watson_pseudopotential_pointwise (secondMoment triMass triRef)
    (inertiaTensor triMass triRef) (inertiaTensor triMass triRef)⁻¹
    (inertiaTensor triMass triRef)⁻¹ (inertiaTensor triMass triRef)
    (modeInertia triMass triRef triMode)
    (fun i l => ∑ k, coriolisZeta triMass triMode k l i * (0 : Fin 3 → ℝ) k)
    (inertiaTensor_eq_secondMoment triMass triRef) (secondMoment_transpose triMass triRef)
    (inertiaTensor_inv_transpose triMass triRef) (inertiaTensor_transpose triMass triRef)
    (inertiaTensor_inv_transpose triMass triRef) (Matrix.nonsing_inv_mul _ hU)
    (Matrix.mul_nonsing_inv _ hU) (Matrix.nonsing_inv_mul _ hU) (Matrix.mul_nonsing_inv _ hU)
    tri_inertia_det hRot
    (modeInertia_sum_rule triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart tri_span
      tri_inertia_det tri_mass_ne_zero)

/-- Known answer: the second moment of the triatomic. -/
theorem tri_secondMoment :
    secondMoment triMass triRef = !![3 / 4, 1 / 4, 0; 1 / 4, 1 / 4, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [secondMoment, triMass, triRef, Fin.sum_univ_three, vecMulVec] <;> norm_num

/-- Known answer: `I_e = tr S − S` for the triatomic. -/
theorem tri_inertiaTensor :
    inertiaTensor triMass triRef = !![1 / 4, -1 / 4, 0; -1 / 4, 3 / 4, 0; 0, 0, 1] := by
  rw [inertiaTensor_eq_secondMoment, tri_secondMoment]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_three] <;> norm_num

/-- Known answer: `[e_z]× e_x = e_y`. -/
example : skewMat ![0, 0, 1] *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
  rw [skewMat_mulVec]
  ext i; fin_cases i <;> simp [cross_apply]

/-- Known answer: `ω(1) = 0`. -/
example (J : Matrix (Fin 3) (Fin 3) ℝ) : bodyOmega J 1 = 0 := by
  ext i; fin_cases i <;> simp [bodyOmega, axialVec]

end Coelestis.VibrationRotation.WatsonPseudopotentialAlgebraTest
