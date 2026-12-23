import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Coulomb flux through a centered sphere (EL-47)

Pull the sphere of radius R back to the unit sphere, so its area element
is R² times the canonical sphere measure. The radial inverse-square field
has the same normal component at every direction, and its flux is q/ε₀.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory
open scoped RealInnerProductSpace

/-- The integral of the Coulomb normal field over a centered sphere equals q/ε₀. -/
theorem coulomb_centered_sphere_flux (q ε R : ℝ) (hε : 0 < ε) (hR : 0 < R) :
    (∫ n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n.val‖ ^ 3)) • (R • n.val), n.val⟫
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = q / ε := by
  have hField (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      R ^ 2 * ⟪(q / (4 * Real.pi * ε * ‖R • n.val‖ ^ 3)) • (R • n.val), n.val⟫ =
        q / (4 * Real.pi * ε) := by
    have hn := mem_sphere_zero_iff_norm.mp n.property
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hn, mul_one,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    field_simp [Real.pi_ne_zero]
  simp_rw [hField]
  rw [integral_const, Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, Measure.real,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

end Coelestis.Electromagnetism
