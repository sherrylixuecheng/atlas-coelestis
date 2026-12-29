import Coelestis.Microstructure.AllenCahnRadialAnnulusBarrier

/-! MK-14 · Explicit opposite residual signs and pure boundary ordering. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example :
    0 ≤ allenCahnAnnulusResidual (1 / 256) 1
      (allenCahnAnnulusBarrier (1 / 256) 1 1 (1 / 8) 1 (fun t => 2 - t / 2)) 0 2 := by
  have hFlow : HasDerivAt (fun t : ℝ => 2 - t / 2) (-(1 / 2)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).const_sub 2
  have h := allenCahn_annulus_barrier_residual (1 / 256) 1 1 (1 / 8) 1
    (fun t => 2 - t / 2) 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    (by norm_num) (by norm_num) (by norm_num) (by simpa using hFlow)
  simpa only [one_mul] using h

example : allenCahnAnnulusBarrier (1 / 256) 1 1 (1 / 8) (-1)
    (fun t => 2 - t / 2) (0, 1) ≤ -1 := by
  exact (allenCahn_annulus_barrier_boundary (1 / 256) 1 3 1 (1 / 8) (fun t => 2 - t / 2) 0
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [allenCahnAnnulusMargin]) (by norm_num [allenCahnAnnulusMargin])).1.1

end Coelestis.Microstructure
