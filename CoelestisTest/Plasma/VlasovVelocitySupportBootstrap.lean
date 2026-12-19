import Coelestis.Plasma.VlasovVelocitySupportBootstrap

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set

-- The vacuum force vanishes at every point.
example (x : VlasovVelocity3) : vlasovUnnormalizedForce (fun _ => 0) x = 0 := by
  simp [vlasovUnnormalizedForce]

-- A free test characteristic can move at any constant speed less than one.
example (u : VlasovVelocity3) (hu : ‖u‖ < 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖u‖ < 1 := by
  apply vlasov_velocity_support_short_time (Z := Unit)
    (fun _ _ _ => (0 : ℝ)) (fun _ s => s • u) (fun _ _ => u) (fun _ => ‖u‖)
    0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using sub_pos.mpr hu) continuous_const
    (fun _ _ => ⟨fun _ => le_rfl, ⟨(), rfl⟩⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ?_ t ht
  intro s _ z
  simpa [vlasovUnnormalizedForce] using hasDerivAt_const s u

end Coelestis.Plasma
