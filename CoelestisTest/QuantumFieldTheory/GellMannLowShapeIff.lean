import Coelestis.QuantumFieldTheory.GellMannLowShapeIff

/-! Tests for QF-92 and QF-146. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Non-vacuity on one level with the zero Hamiltonian: overlap and state are constantly one. -/
example : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) • (0 : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
    (0 : ℂ →L[ℂ] ℂ) 1 = (ContinuousLinearMap.id ℂ ℂ) ((0 : ℂ →L[ℂ] ℂ) 1) • (1 : ℂ) :=
  gellMannLow_shape_iff_eigenvector (E := ℂ) 0 (ContinuousLinearMap.id ℂ ℂ) 0 (fun _ _ => 1)
    (fun _ _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1
    (Eventually.of_forall fun _ => ⟨one_ne_zero, Eventually.of_forall fun _ => rfl,
      hasDerivAt_const _ _, hasDerivAt_const _ _, by simpa using hasDerivAt_const (1 : ℝ) (1 : ℂ),
      by simp⟩)
    tendsto_const_nhds

/-- The lower block alone does have the eigenvector `(√3/2, -1/2)` with eigenvalue `-1`: the
failure in the witness comes from the first level only. -/
example : √3 * (-1 / 2) = (-1) * (√3 / 2) ∧
    √3 * (√3 / 2) + 2 * (-1 / 2) = (-1) * (-1 / 2 : ℝ) := by
  have h : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  constructor
  · ring
  · linear_combination (1 / 2) * h

end Coelestis.QuantumFieldTheory
