import Coelestis.NuclearPhysics.BetheBlochTransverseError

/-! A one-electron hop with nonzero projections on two perpendicular axes. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics Matrix Metric
open scoped BigOperators Interval RealInnerProductSpace

private noncomputable def axis (j : Fin 3) : BetheDirection :=
  ⟨EuclideanSpace.single j (1 : ℝ), by simp [mem_sphere, dist_zero_right]⟩

private noncomputable def position (_ : Fin 1) (a : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  if a = 0 then 0 else EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private noncomputable def hopping : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private theorem position_bound (k : Fin 1) (a : Fin 2) : ‖position k a‖ ≤ 2 := by
  fin_cases a
  · norm_num [position]
  · unfold position
    simp only [Fin.isValue, one_ne_zero, if_false]
    exact (norm_add_le _ _).trans (by norm_num)

example : ⟪(axis 0).val, (axis 1).val⟫ = 0 := by
  simp [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- The transition projects onto the second axis, with unit current square at zero. -/
example :
    betheFrameCurrentSq (1 : Matrix (Fin 2) (Fin 2) ℂ) hopping position 0 1
      1 (axis 0, axis 1) 0 = 1 := by
  norm_num [betheFrameCurrentSq, betheCoordinateTransition, betheBondCurrent, betheBondPhase,
    hopping, position, axis, betheProjectedPosition, EuclideanSpace.inner_single_left,
    PiLp.single_apply, Fin.sum_univ_one, intervalIntegral.integral_const, Complex.real_smul,
    Complex.normSq_I]

/-- A finite-wave-number bound on the active transverse channel with a common radius. -/
example :
    let basis : Matrix (Fin 2) (Fin 2) ℂ := 1
    |betheFrameCurrentSq basis hopping position 0 1 1 (axis 0, axis 1) Real.pi -
      betheFrameCurrentSq basis hopping position 0 1 1 (axis 0, axis 1) 0| ≤
      2 * 2 * betheBondTransitionSize basis hopping position 0 1 1 ^ 2 * |Real.pi| /
        (Fintype.card (Fin 1) : ℝ) :=
  bethe_frame_current_sq_sub_dipole_bound 1 hopping position 0 1 1 2 Real.pi
    (axis 0, axis 1) (by norm_num) position_bound

end CoelestisTest.NuclearPhysics
