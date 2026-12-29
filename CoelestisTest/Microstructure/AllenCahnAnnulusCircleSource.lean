import Coelestis.Microstructure.AllenCahnAnnulusCircleSource

/-! MK-14 · On the zero background, the zero circle state has zero restricted forcing. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open MeasureTheory Set

example : ∃ N : AllenCahnIntervalL2 → AllenCahnIntervalL2,
    allenCahnRealPositiveRestriction (N 0) = 0 ∧ allenCahnIntervalOddReal (N 0) := by
  obtain ⟨N, _, hOdd, hAE, _⟩ := allenCahn_annulus_circle_source 1 2 1 1 3
    (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    continuous_const
    (by simp only [deriv_const']; exact continuous_const)
    (by simp only [deriv_const']; exact continuous_const)
  refine ⟨N, ?_, hOdd 0⟩
  apply Lp.ext
  filter_upwards [hAE 0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))] with y hF hZero
  rw [hF]
  simp only [map_zero, hZero, Pi.zero_apply]
  norm_num [allenCahnAnnulusClippedSource]

end Coelestis.Microstructure
