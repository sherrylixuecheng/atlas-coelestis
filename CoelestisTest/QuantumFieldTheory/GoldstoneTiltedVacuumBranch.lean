import Coelestis.QuantumFieldTheory.GoldstoneTiltedVacuumBranch
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A positive source of strength 24 selects radius two and transverse curvature 12. -/

set_option autoImplicit false
open scoped RealInnerProductSpace InnerProductSpace

namespace Coelestis.QuantumFieldTheory

private abbrev SampleSpace := EuclideanSpace ℝ (Fin 2)
private noncomputable def sourceAxis : SampleSpace := WithLp.toLp 2 ![1, 0]
private noncomputable def transverseAxis : SampleSpace := WithLp.toLp 2 ![0, 1]

private theorem sourceAxis_norm : ‖sourceAxis‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [sourceAxis, Fin.sum_univ_two]

example :
    (∀ x : SampleSpace, x ≠ (2 : ℝ) • sourceAxis →
      goldstoneTiltedQuartic 1 1 ((24 : ℝ) • sourceAxis) ((2 : ℝ) • sourceAxis) <
        goldstoneTiltedQuartic 1 1 ((24 : ℝ) • sourceAxis) x) ∧
    fderiv ℝ (fderiv ℝ (goldstoneTiltedQuartic 1 1 ((24 : ℝ) • sourceAxis)))
      ((2 : ℝ) • sourceAxis) transverseAxis transverseAxis = 12 := by
  obtain ⟨t, ht, _, hEq, hMin, hCurvature⟩ := goldstone_tilted_vacuum_branch 1 1 24 sourceAxis
    sourceAxis_norm (by norm_num) (by norm_num) (by norm_num)
  have hFactor : (t - 2) * (t ^ 2 + 2 * t + 3) = 0 := by
    linear_combination (1 / 4 : ℝ) * hEq
  have htPos : 0 < t := by linarith only [ht]
  have htTwo : t = 2 := sub_eq_zero.mp ((mul_eq_zero.mp hFactor).resolve_right (by positivity))
  subst t
  refine ⟨hMin, ?_⟩
  have hPerp : ⟪sourceAxis, transverseAxis⟫_ℝ = 0 := by
    norm_num [sourceAxis, transverseAxis, PiLp.inner_apply, Fin.sum_univ_two]
  have hNorm : ‖transverseAxis‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [transverseAxis, Fin.sum_univ_two]
  have h := hCurvature transverseAxis hPerp
  norm_num [hNorm] at h
  exact h

end Coelestis.QuantumFieldTheory
