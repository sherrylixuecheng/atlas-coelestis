import Coelestis.Microstructure.AllenCahnRadialAnnulusForcing

/-! MK-14 · Clipped source above the physical range and its Lipschitz bound. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example : allenCahnAnnulusClippedSource 1 2 1 (fun _ => 0) 2 3 = 0 := by
  norm_num [allenCahnAnnulusClippedSource, Real.rpow_neg, Real.rpow_one]

example :
    |allenCahnAnnulusClippedSource 1 2 1 (fun _ => 0) 2 3 -
      allenCahnAnnulusClippedSource 1 2 1 (fun _ => 0) 2 2| ≤ 2 := by
  have h := (allenCahn_annulus_clipped_source_bounds 1 2 1 1 (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num)).1 2 (by norm_num) 3 2
  norm_num at h
  exact h

end Coelestis.Microstructure
