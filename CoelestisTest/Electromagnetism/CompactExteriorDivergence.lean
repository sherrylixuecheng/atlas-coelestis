import Coelestis.Electromagnetism.CompactExteriorDivergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-! # EL-18 · Exact compact flux through the unit sphere -/

set_option autoImplicit false

open Set Metric MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace Coelestis.Electromagnetism

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => Metric.sphere (0 : E) 1

private theorem unit_norm (n : S) : ‖(n : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp n.property

private noncomputable def fixtureBump : ContDiffBump (0 : E) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def fixtureField (x : E) : E := fixtureBump x • x

/-- The field equals the radial unit vector on the unit sphere and has compact
support. The exterior divergence integral is minus the actual unit-sphere area. -/
example :
    (∫ x in {x : E | 1 < dist x 0}, LiebThirring.positionDivergence fixtureField x) =
      -(4 * Real.pi) := by
  have hJ : ContDiff ℝ 1 fixtureField := fixtureBump.contDiff.smul contDiff_id
  have hJc : HasCompactSupport fixtureField := fixtureBump.hasCompactSupport.smul_right
  rw [compact_exterior_divergence (0 : E) zero_lt_one fixtureField hJ hJc]
  have hval (n : S) : fixtureField n.val = n.val := by
    have hmem : n.val ∈ closedBall (0 : E) fixtureBump.rIn := by
      rw [mem_closedBall_zero_iff]
      exact (unit_norm n).le
    rw [fixtureField, fixtureBump.one_of_mem_closedBall hmem, one_smul]
  have hp (n : S) : (1 : ℝ) ^ 2 * ⟪fixtureField (0 + (1 : ℝ) • n.val), n.val⟫_ℝ = 1 := by
    simp [hval, real_inner_self_eq_norm_sq, unit_norm]
  simp_rw [hp]
  rw [integral_const, smul_eq_mul, mul_one, Measure.toSphere_real_apply_univ,
    measureReal_def, EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)] <;> ring

end Coelestis.Electromagnetism
