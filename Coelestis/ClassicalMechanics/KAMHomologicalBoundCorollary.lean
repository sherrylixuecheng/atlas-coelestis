import Coelestis.ClassicalMechanics.KAMFourierHomological
namespace Coelestis.ClassicalMechanics
set_option autoImplicit false
/-- The homological coefficient bound applies mode by mode under the Diophantine divisor estimate. -/
theorem kam_mode_bound {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ)
    (a : ℂ) (γ τ : ℝ) (hγ : 0 < γ)
    (hSmallDivisor : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) :
    ‖a / ((kamFrequencyDivisor k ω : ℂ) * I)‖ ≤ ‖a‖ * kamLatticeWeight τ k / γ :=
  kam_homological_coefficient_bound k ω a γ τ hγ hSmallDivisor
end Coelestis.ClassicalMechanics
