import CoelestisStatements.ClassicalMechanics.PendulumNativeLibrationAssembly
import Mathlib.Tactic

/-!
# CM-17 nonvacuity and period normalization

A pendulum of length four with unit gravitational acceleration, released from rest at
`-π/2`, has least positive period `8 K(1/2)`. The negative initial angle also exercises the
reflected branch of the native result.
-/

set_option autoImplicit false

namespace CoelestisTest.ClassicalMechanics

open scoped Time

private def pendulum : _root_.ClassicalMechanics.SimplePendulum where
  m := 2
  ℓ := 4
  g := 1
  m_pos := by norm_num
  ℓ_pos := by norm_num
  g_pos := by norm_num

example : ∃ θ : Time → EuclideanSpace ℝ (Fin 1),
    pendulum.IsSolution θ ∧ θ 0 0 = -(Real.pi / 2) ∧ ∂ₜ θ 0 = 0 ∧
      IsLeast {P : ℝ | 0 < P ∧ ∀ t : Time, θ (t + Time.toRealCLE.symm P) = θ t}
        (8 * Real.completeEllipticK (1 / 2)) := by
  have hNeg : -(Real.pi / 2) < 0 := by linarith [Real.pi_pos]
  have hBound : |-(Real.pi / 2)| < Real.pi := by
    rw [abs_of_neg hNeg, neg_neg]
    linarith [Real.pi_pos]
  obtain ⟨θ, hSolution, hAngle, hRest, hLeast, -⟩ :=
    Coelestis.ClassicalMechanics.pendulum_native_libration_exact_period pendulum hNeg.ne hBound
  have hFormula : pendulum.periodFormula (-(Real.pi / 2)) =
      8 * Real.completeEllipticK (1 / 2) := by
    rw [pendulum.periodFormula_neg]
    unfold _root_.ClassicalMechanics.SimplePendulum.periodFormula
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hSinSq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hSinSq]
    change 4 * Real.sqrt (4 / 1) * Real.completeEllipticK (1 / 2) =
      8 * Real.completeEllipticK (1 / 2)
    rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  exact ⟨θ, hSolution, hAngle, hRest, hFormula ▸ hLeast⟩

end CoelestisTest.ClassicalMechanics
