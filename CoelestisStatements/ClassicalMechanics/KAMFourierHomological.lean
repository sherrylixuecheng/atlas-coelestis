import Mathlib

/-!
# CM-14 · Fourier inversion of the angle-dependent homological equation

For a Fourier perturbation without resonant modes, divide each coefficient
by i k·ω. The Diophantine inequality bounds that division by the expected
power of the lattice norm. For a summable weighted spectrum, the resulting
series converges absolutely and differentiates along the torus flow to
the original Fourier perturbation. This is the homological equation in a
KAM step. Nonlinear conjugation estimates, analytic strip loss and
iteration to an invariant torus remain separate.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.ClassicalMechanics

/-- Torus Fourier wave indexed by an integer lattice mode. -/
noncomputable def kamFourierPhase {n : ℕ} (k : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  Complex.exp ((↑(∑ i, (k i : ℝ) * θ i) : ℂ) * I)

/-- Directional divisor for frequency ω. -/
def kamFrequencyDivisor {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ) : ℝ :=
  ∑ i, (k i : ℝ) * ω i

/-- Polynomial loss allowed by the Diophantine bound. -/
noncomputable def kamLatticeWeight {n : ℕ} (τ : ℝ) (k : Fin n → ℤ) : ℝ :=
  (1 + ∑ i, |(k i : ℝ)|) ^ τ

/-- Directional differentiation of the exact torus phase produces the divisor. -/
theorem kam_phase_directional_derivative {n : ℕ} (k : Fin n → ℤ)
    (θ ω : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => kamFourierPhase k (fun i => θ i + s * ω i))
      (kamFourierPhase k (fun i => θ i + t * ω i) * ((kamFrequencyDivisor k ω : ℂ) * I)) t := by
  sorry

/-- Diophantine inversion bounds a Fourier coefficient after dividing by its
directional divisor. -/
theorem kam_homological_coefficient_bound {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ)
    (a : ℂ) (γ τ : ℝ) (hγ : 0 < γ)
    (hSmallDivisor : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) :
    ‖a / ((kamFrequencyDivisor k ω : ℂ) * I)‖ ≤
      ‖a‖ * kamLatticeWeight τ k / γ := by
  sorry

/-- The Diophantine inverse simultaneously solves the single-mode homological
equation and obeys its polynomial small-divisor bound. -/
theorem kam_homological_mode_solution {n : ℕ} (k : Fin n → ℤ) (a : ℂ)
    (θ ω : Fin n → ℝ) (γ τ : ℝ) (hγ : 0 < γ)
    (hSmallDivisor : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (a / ((kamFrequencyDivisor k ω : ℂ) * I)) *
      kamFourierPhase k (fun i => θ i + s * ω i))
      (a * kamFourierPhase k (fun i => θ i + t * ω i)) t ∧
    ‖a / ((kamFrequencyDivisor k ω : ℂ) * I)‖ ≤
      ‖a‖ * kamLatticeWeight τ k / γ := by
  sorry

set_option maxHeartbeats 800000 in
/-- The Fourier homological equation holds along every unperturbed torus orbit. -/
theorem kam_fourier_homological_equation {n : ℕ}
    (k : ℕ → Fin n → ℤ) (a : ℕ → ℂ) (θ ω : Fin n → ℝ)
    (γ τ : ℝ) (hγ : 0 < γ)
    (hSmallDivisor : ∀ j, γ / kamLatticeWeight τ (k j) ≤ |kamFrequencyDivisor (k j) ω|)
    (hFourier : Summable (fun j => ‖a j‖))
    (hWeighted : Summable (fun j => ‖a j‖ * kamLatticeWeight τ (k j) / γ)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' j : ℕ,
      (a j / ((kamFrequencyDivisor (k j) ω : ℂ) * I)) *
        kamFourierPhase (k j) (fun i => θ i + s * ω i))
      (∑' j : ℕ, a j * kamFourierPhase (k j) (fun i => θ i + t * ω i)) t := by
  sorry

end Coelestis.ClassicalMechanics
