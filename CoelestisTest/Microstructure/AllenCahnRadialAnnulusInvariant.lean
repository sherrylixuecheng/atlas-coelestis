import Coelestis.Microstructure.AllenCahnRadialAnnulusInvariant

/-! MK-14 · A classical pure phase satisfies both clipped and physical equations. -/

set_option autoImplicit false

namespace Coelestis.Microstructure

example : allenCahnAnnulusClippedResidual 1 2 (fun _ => 1) 1 2 = 0 := by
  norm_num [allenCahnAnnulusClippedResidual]

example : allenCahnAnnulusResidual 1 2 (fun _ => (-1)) 1 2 = 0 := by
  have h := allenCahn_annulus_clipped_invariant (fun _ => (-1)) 1 1 3 2 2
    (by norm_num) (by norm_num) (by norm_num) continuous_const
    (fun _ => differentiable_const _) (fun _ => differentiable_const _)
    (fun _ => by simp) (fun _ _ _ _ => by norm_num [allenCahnAnnulusClippedResidual])
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
  exact h.2 1 (by constructor <;> norm_num) 2 (by constructor <;> norm_num)

end Coelestis.Microstructure
