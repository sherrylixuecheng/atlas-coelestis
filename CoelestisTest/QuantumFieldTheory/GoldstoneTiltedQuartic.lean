import CoelestisStatements.QuantumFieldTheory.GoldstoneTiltedQuartic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A matched source at a two-component displacement lifts the transverse curvature to 12. -/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Coelestis.QuantumFieldTheory

private abbrev Space := EuclideanSpace ℝ (Fin 2)
private noncomputable def vacuum : Space := WithLp.toLp 2 ![2, 0]
private noncomputable def radial : Space := WithLp.toLp 2 ![1, 0]
private noncomputable def transverse : Space := WithLp.toLp 2 ![0, 1]
private noncomputable def source : Space := (12 : ℝ) • vacuum

private theorem vacuum_norm_sq : ‖vacuum‖ ^ 2 = 4 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [vacuum, Fin.sum_univ_two]

example :
    (∀ x : Space, x ≠ vacuum → goldstoneTiltedQuartic 1 1 source vacuum <
      goldstoneTiltedQuartic 1 1 source x) ∧
    fderiv ℝ (fderiv ℝ (goldstoneTiltedQuartic 1 1 source)) vacuum transverse transverse = 12 ∧
    fderiv ℝ (fderiv ℝ (goldstoneTiltedQuartic 1 1 source)) vacuum radial radial = 44 := by
  have hTransverse : ‖transverse‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [transverse, Fin.sum_univ_two]
  have hRadial : ‖radial‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [radial, Fin.sum_univ_two]
  refine ⟨goldstone_tilted_quartic_strict_min 1 1 source vacuum (by norm_num) ?_ ?_, ?_, ?_⟩
  · norm_num [vacuum_norm_sq]
  · norm_num [source, vacuum_norm_sq]
  · rw [goldstone_tilted_quartic_hessian, vacuum_norm_sq, real_inner_self_eq_norm_sq, hTransverse]
    norm_num [vacuum, transverse, PiLp.inner_apply, Fin.sum_univ_two]
  · rw [goldstone_tilted_quartic_hessian, vacuum_norm_sq, real_inner_self_eq_norm_sq, hRadial]
    norm_num [vacuum, radial, PiLp.inner_apply, Fin.sum_univ_two]

end Coelestis.QuantumFieldTheory
