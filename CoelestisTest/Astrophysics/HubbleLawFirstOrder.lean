import Coelestis.Astrophysics.HubbleLawFirstOrder

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Filter Set Cosmology Cosmology.FLRW.FriedmannEquation
open scoped Topology Time

private def unitLightSpeed : SpeedOfLight := ⟨1, one_pos⟩

example :
    Tendsto (fun τ : ℝ =>
      (FLRW.milne unitLightSpeed).redshift ⟨1⟩ ⟨τ⟩ /
        (FLRW.milne unitLightSpeed).properDistance
          ((FLRW.milne unitLightSpeed).comovingDistance unitLightSpeed ⟨τ⟩ ⟨1⟩) ⟨1⟩)
      (𝓝[≠] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
  have ht : (⟨1⟩ : Time) ∈ (FLRW.milne unitLightSpeed).I := by
    change (0 : ℝ) < 1
    exact one_pos
  have h := flrw_redshift_div_present_distance_tendsto (FLRW.milne unitLightSpeed)
    unitLightSpeed ⟨1⟩ ht
  have hKnown : hubbleConstant (FLRW.milne unitLightSpeed).a ⟨1⟩ /
      (unitLightSpeed : ℝ) = 1 := by
    change hubbleConstant (milneScaleFactor unitLightSpeed) ⟨1⟩ / (unitLightSpeed : ℝ) = 1
    rw [hubbleConstant, deriv_milneScaleFactor]
    norm_num [milneScaleFactor, unitLightSpeed, show (unitLightSpeed : ℝ) = 1 from rfl]
  simpa only [hKnown] using h

end Coelestis.Astrophysics
