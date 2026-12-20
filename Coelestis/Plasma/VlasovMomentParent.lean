import Coelestis.Plasma.VlasovPoissonMomentSupportAssembly
import Mathlib

/-! PL-15 parent interface for conditional short-time moment/support closure.
The kinetic support, density and characteristic-flow assumptions remain explicit. -/
set_option autoImplicit false
namespace Coelestis.Plasma
open MeasureTheory

theorem vlasov_moment_parent_support
    {Z : Type*}
    (f : ℝ → VlasovVelocity3 → VlasovVelocity3 → ℝ)
    (position velocity : Z → ℝ → VlasovVelocity3) (speed : ℝ → ℝ)
    (M B S T : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hS : 0 < S) (hT : 0 ≤ T)
    (hSmall : ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 * T < S - speed 0)
    (hContinuous : Continuous speed)
    (hMax : ∀ t ∈ Set.Icc 0 T, (∀ z, ‖velocity z t‖ ≤ speed t) ∧
      ∃ z, ‖velocity z t‖ = speed t)
    (hf0 : ∀ t ∈ Set.Icc 0 T, ∀ x v, 0 ≤ f t x v)
    (hfM : ∀ t ∈ Set.Icc 0 T, ∀ x v, f t x v ≤ M)
    (hf : ∀ t ∈ Set.Icc 0 T, ∀ x, Integrable (f t x))
    (hSupport : ∀ t ∈ Set.Icc 0 T, ∀ x v, speed t < ‖v‖ → f t x v = 0)
    (hρ : ∀ t ∈ Set.Icc 0 T, Integrable (fun x => ∫ v, f t x v))
    (hMass : ∀ t ∈ Set.Icc 0 T, (∫ x, ∫ v, f t x v) ≤ B)
    (hFlow : ∀ t ∈ Set.Icc 0 T, ∀ z, HasDerivAt (velocity z)
      (vlasovUnnormalizedForce (fun x => ∫ v, f t x v) (position z t)) t)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    speed t < S ∧ ∀ x,
      ‖vlasovUnnormalizedForce (fun y => ∫ v, f t y v) x‖ ≤
        ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 :=
  vlasov_poisson_moment_support_assembly f position velocity speed M B S T hM hB hS hT
    hSmall hContinuous hMax hf0 hfM hf hSupport hρ hMass hFlow t ht

end Coelestis.Plasma
