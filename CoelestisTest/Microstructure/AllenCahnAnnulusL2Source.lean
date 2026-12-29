import Coelestis.Microstructure.AllenCahnAnnulusL2Source

/-! MK-14 · The symmetric zero background sends the zero `L²` state to zero. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

open Set MeasureTheory

example : ∃ N : AllenCahnRealIntervalL2 → AllenCahnRealIntervalL2,
    N 0 = 0 ∧
    ∀ v, N v =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun y =>
      allenCahnAnnulusClippedSource 1 2 1 (fun _ => 0) (1 + (3 - 1) * y) (v y) := by
  obtain ⟨N, hN, _⟩ := allenCahn_annulus_realL2_source_exists_unique 1 2 1 1 3
    (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    continuous_const
    (by simp only [deriv_const']; exact continuous_const)
    (by simp only [deriv_const']; exact continuous_const)
  refine ⟨N, ?_, hN.2⟩
  apply Lp.ext
  filter_upwards [hN.2 0, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))] with y hFy hZero
  rw [hFy, hZero]
  norm_num [allenCahnAnnulusClippedSource]

end Coelestis.Microstructure
