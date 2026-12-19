import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Wulff inequality from the first Minkowski variation (SF-09)

For a positive-volume competitor with the same volume as the Wulff body,
take the cubed Brunn–Minkowski bound for its outer parallel volume and
identify the right derivative with anisotropic perimeter. At a volume-matched
Wulff body, homogeneity gives the derivative of `V(1+t)^3`. The theorem
takes the Brunn–Minkowski inequality and the perimeter identification as
geometric inputs, independently of the orientation set or combinatorial type.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set Topology

namespace Coelestis.Surface

/-- Comparison with the Wulff first variation for equal positive volumes. -/
theorem wulff_of_minkowski_volume_variation (parallelVolume : ℝ → ℝ)
    (volume perimeter : ℝ) (hVolume : 0 < volume) (hBase : parallelVolume 0 = volume)
    (hVariation : HasDerivWithinAt parallelVolume perimeter (Ici 0) 0)
    (hBrunnMinkowski : ∀ t > 0, volume * (1 + t)^3 ≤ parallelVolume t) :
    3 * volume ≤ perimeter := by
  have hPoly : HasDerivAt (fun t : ℝ => volume * (1 + t)^3) (3 * volume) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3).const_mul volume using 1 <;>
      simp [id, mul_comm]
  have hDiff := (hVariation.mono Ioi_subset_Ici_self).sub hPoly.hasDerivWithinAt
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hDiff
  have hSet : Ioi (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp only [mem_diff, mem_Ioi, mem_singleton_iff]; grind
  rw [hSet] at hs
  have hNonneg : 0 ≤ perimeter - 3 * volume := by
    refine ge_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field]
    simp only [Pi.sub_apply, hBase, add_zero, one_pow, mul_one, sub_self, sub_zero]
    exact div_nonneg (sub_nonneg.mpr (hBrunnMinkowski t ht)) ht.le
  linarith

end Coelestis.Surface
