import Coelestis.ClassicalMechanics.KAMFourierHomological
namespace Coelestis.ClassicalMechanics
set_option autoImplicit false
/-- The Fourier homological equation for a single nonzero mode. -/
theorem kam_single_mode_equation {n : ℕ} (k : Fin n → ℤ) (a : ℂ)
    (θ ω : Fin n → ℝ) (γ τ : ℝ) (hγ : 0 < γ)
    (hSmallDivisor : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (a / ((kamFrequencyDivisor k ω : ℂ) * I)) *
      kamFourierPhase k (fun i => θ i + s * ω i))
      (a * kamFourierPhase k (fun i => θ i + t * ω i)) t := by
  have h := kam_phase_directional_derivative k θ ω t
  have hne : (kamFrequencyDivisor k ω : ℂ) * I ≠ 0 := by
    have hw : 0 < kamLatticeWeight τ k := by unfold kamLatticeWeight; positivity
    have hd : 0 < γ / kamLatticeWeight τ k := div_pos hγ hw
    exact_mod_cast (ne_of_gt (hd.trans_le hSmallDivisor))
  convert (h.const_mul (a / ((kamFrequencyDivisor k ω : ℂ) * I))) using 1 <;>
    field_simp [hne]
end Coelestis.ClassicalMechanics
