import Coelestis.CriticalPhenomena.WidomRightFieldMagnetization
import Mathlib.Analysis.Normed.Module.Convex

/-! The homogeneous cusp `f(t,h) = -|t||h|` supplies a joint witness.
Its positive-field magnetization at `t = -1` equals one. -/

set_option autoImplicit false

open Set

namespace Coelestis.CriticalPhenomena

private def cuspFreeEnergy (t h : ℝ) : ℝ := -(|t| * |h|)

private theorem cuspFreeEnergy_hom (l : ℝ) (hl : 0 < l) (t h : ℝ) :
    cuspFreeEnergy (l ^ (1 / 2 : ℝ) * t) (l ^ (1 / 2 : ℝ) * h) = l * cuspFreeEnergy t h := by
  rw [cuspFreeEnergy, cuspFreeEnergy, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hl _)]
  rw [← Real.sqrt_eq_rpow]
  linear_combination -(|t| * |h|) * Real.sq_sqrt hl.le

private theorem cuspFreeEnergy_concave : ConcaveOn ℝ univ (cuspFreeEnergy (-1)) := by
  have h : ConcaveOn ℝ univ (fun h : ℝ => -‖h‖) := (convexOn_univ_norm (E := ℝ)).neg
  change ConcaveOn ℝ univ (fun x : ℝ => -(|(-1 : ℝ)| * |x|))
  simpa [Real.norm_eq_abs] using h

private theorem cuspFreeEnergy_rightMagnetization :
    widomRightFieldMagnetization cuspFreeEnergy (-1) = 1 := by
  have h : HasDerivWithinAt (cuspFreeEnergy (-1)) (-1) (Ioi 0) 0 := by
    refine (hasDerivAt_neg' (0 : ℝ)).hasDerivWithinAt.congr (fun h hh => ?_) ?_
    · simp [cuspFreeEnergy, abs_of_pos (mem_Ioi.1 hh)]
    · simp [cuspFreeEnergy]
  simp only [widomRightFieldMagnetization, h.derivWithin (uniqueDiffWithinAt_Ioi 0), neg_neg]

example : widomRightFieldMagnetization cuspFreeEnergy (-1) = 1 :=
  cuspFreeEnergy_rightMagnetization

example : ¬ DifferentiableAt ℝ (cuspFreeEnergy (-2)) 0 :=
  (widom_even_field_cusp_of_nonzero_magnetization
    (aT := 1 / 2) (aH := 1 / 2) (by norm_num)
    cuspFreeEnergy_concave cuspFreeEnergy_hom (by norm_num)
    (by intro h; simp [cuspFreeEnergy])
    (by rw [cuspFreeEnergy_rightMagnetization]; norm_num)).2

end Coelestis.CriticalPhenomena
