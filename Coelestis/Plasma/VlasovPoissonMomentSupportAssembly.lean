import Coelestis.Plasma.VlasovVelocitySupportBootstrap

/-! PL-15 conditional short-time moment/support closure assembly. -/

set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace Coelestis.Plasma

theorem vlasov_poisson_moment_support_assembly {Z : Type*}
    (f : ℝ → VlasovVelocity3 → VlasovVelocity3 → ℝ)
    (position velocity : Z → ℝ → VlasovVelocity3) (speed : ℝ → ℝ)
    (M B S T : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hS : 0 < S) (hT : 0 ≤ T)
    (hSmall : ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 * T <
      S - speed 0)
    (hContinuous : Continuous speed)
    (hMax : ∀ t ∈ Icc 0 T, (∀ z, ‖velocity z t‖ ≤ speed t) ∧
      ∃ z, ‖velocity z t‖ = speed t)
    (hf0 : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v)
    (hfM : ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ M)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, Integrable (f t x))
    (hSupport : ∀ t ∈ Icc 0 T, ∀ x v, speed t < ‖v‖ → f t x v = 0)
    (hρ : ∀ t ∈ Icc 0 T, Integrable (fun x => ∫ v, f t x v))
    (hMass : ∀ t ∈ Icc 0 T, (∫ x, ∫ v, f t x v) ≤ B)
    (hFlow : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (velocity z)
      (vlasovUnnormalizedForce (fun x => ∫ v, f t x v) (position z t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    speed t < S ∧ ∀ x,
      ‖vlasovUnnormalizedForce (fun y => ∫ v, f t y v) x‖ ≤
        ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 := by
  have hs : speed t < S := vlasov_velocity_support_short_time f position velocity speed
    M B S T hM hB hS hT hSmall hContinuous hMax hf0 hfM hf hSupport hρ hMass hFlow t ht
  refine ⟨hs, ?_⟩
  intro x
  exact vlasov_force_bounded_by_velocity_ball (f t) M B S hM hS
    (hf0 t ht) (hfM t ht) (hf t ht)
    (fun y v hv => hSupport t ht y v (hs.trans_le hv)) (hρ t ht) (hMass t ht) x

end Coelestis.Plasma
