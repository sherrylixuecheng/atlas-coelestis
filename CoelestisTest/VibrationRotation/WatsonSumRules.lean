import Coelestis.VibrationRotation.WatsonSumRules
import CoelestisTest.VibrationRotation.WatsonClassicalHamiltonian

/-!
# Tests for VR-13 · Watson's sum rules and the Darling–Dennison weight

1. **Non-vacuity.** The planar triatomic of the classical tests (masses `(1/8, 1/8, 1/4)`, three
   in-plane modes) satisfies every hypothesis of the completeness relation `modeSum_parseval`,
   including `Σ m = 1/2 ≠ 0`, and of `hasDerivAt_log_darlingDennisonWeight` at `Q = 0`, where
   `I'' = I_e`.
2. **Known answers.** The mass-weighted norm of mode 0 is `1`; Jacobi's formula on the line
   `1 + t · diag(1, 2, 3)` gives `d/dt det = 6` at `t = 0`; and `e_z · ζ_12 = ⟨c_2, e_z × c_1⟩ = 1`
   matches the classical test's `ζ_12 = e_z`.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation.WatsonSumRulesTest

open Matrix Coelestis.VibrationRotation Coelestis.VibrationRotation.WatsonClassicalTest

theorem tri_mass_ne_zero : ∑ α, triMass α ≠ 0 := by
  simp [triMass, Fin.sum_univ_three]; norm_num

/-- Non-vacuity of the completeness relation. -/
example (x y : Fin 3 → Fin 3 → ℝ) :
    ∑ k, massDot triMass (fun α => triMode α k) x * massDot triMass (fun α => triMode α k) y =
      massDot triMass x y -
        (∑ α, triMass α)⁻¹ * ((∑ α, triMass α • x α) ⬝ᵥ (∑ α, triMass α • y α)) -
        rotMoment triMass triRef x ⬝ᵥ
          ((inertiaTensor triMass triRef)⁻¹ *ᵥ rotMoment triMass triRef y) :=
  modeSum_parseval triMass triRef triMode tri_com tri_trans tri_ortho tri_eckart tri_span
    tri_inertia_det tri_mass_ne_zero x y

theorem tri_watsonHalfInertia_zero :
    watsonHalfInertia triMass triRef triMode 0 = inertiaTensor triMass triRef := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [watsonHalfInertia, inertiaFirstOrder, bodyVelocity]

/-- Non-vacuity of the Darling–Dennison log-derivative at equilibrium. -/
example (k : Fin 3) :
    HasDerivAt (fun t : ℝ => Real.log
        ((effectiveInertia triMass triRef triMode (0 + t • Pi.single k 1))⁻¹).det / 4)
      (-(1 / 4 : ℝ) * ((watsonHalfInertia triMass triRef triMode 0)⁻¹ *
        inertiaFirstOrder triMass triRef (fun α => triMode α k)).trace) 0 :=
  hasDerivAt_log_darlingDennisonWeight triMass triRef triMode tri_com tri_trans tri_ortho
    tri_eckart tri_span tri_inertia_det 0 k (by rw [tri_watsonHalfInertia_zero]; exact tri_inertia_det)

/-- Known answer: mode 0 has unit mass-weighted norm. -/
theorem tri_mode_norm : massDot triMass (fun α => triMode α 0) (fun α => triMode α 0) = 1 := by
  simp [massDot, triMass, triMode, Fin.sum_univ_three, dotProduct]; norm_num

/-- Known answer for Jacobi's formula: `d/dt det(1 + t · diag(1,2,3)) = 6` at `t = 0`. -/
example : HasDerivAt (fun t : ℝ => ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
    t • Matrix.diagonal ![1, 2, 3]).det) 6 0 := by
  have h := hasDerivAt_det_line (1 : Matrix (Fin 3) (Fin 3) ℝ) (Matrix.diagonal ![1, 2, 3])
  have hv : (adjugate (1 : Matrix (Fin 3) (Fin 3) ℝ) * Matrix.diagonal ![1, 2, 3]).trace = 6 := by
    rw [adjugate_one, one_mul, trace_fin_three]; simp; norm_num
  rwa [hv] at h

/-- Known answer: `e_z · ζ_12 = ⟨c_2, e_z × c_1⟩ = 1`. -/
example : massDot triMass (fun α => triMode α 2) (fun α => ![0, 0, 1] ⨯₃ triMode α 1) = 1 := by
  rw [← coriolisZeta_dot_eq, tri_zeta]; simp [dotProduct, Fin.sum_univ_three]

end Coelestis.VibrationRotation.WatsonSumRulesTest
