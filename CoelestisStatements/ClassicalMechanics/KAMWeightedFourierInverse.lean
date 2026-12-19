import CoelestisStatements.ClassicalMechanics.KAMFourierHomological

/-!
# CM-14 · Bounded Fourier right inverse between analytic widths

The coefficientwise homological inverse maps the full absolutely summable
Fourier spectrum to the reduced width, with the explicit width-loss constant.
The inverse solves each nonresonant Fourier equation and its weighted
summability follows from that of the input. This treats the linear
homological operator about the unperturbed torus. A nonlinear torus
conjugation and its linearized right inverse still require estimates.

## CM-14 · Absorbing Diophantine loss by reducing analytic width

The homological inverse multiplies each Fourier coefficient by at most
(1+|k|₁)^τ/γ. A positive width loss δ absorbs this polynomial weight,
with explicit constant exp(τ(log(τ/δ)−1)+δ). This is a one-step analytic
estimate and does not implement the nonlinear KAM iteration.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- Exponential width loss dominates the polynomial Diophantine factor. -/
theorem kam_polynomial_width_loss (x τ δ : ℝ) (hx : 0 < x) (hτ : 0 < τ) (hδ : 0 < δ) :
    x ^ τ ≤ Real.exp (τ * (Real.log (τ / δ) - 1) + δ * x) := by
  sorry

/-- A coefficient inverse at reduced width has an explicit loss factor. -/
theorem kam_analytic_coefficient_bound {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ)
    (a : ℂ) (γ τ δ : ℝ) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hSmall : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) :
    ‖a / ((kamFrequencyDivisor k ω : ℂ) * Complex.I)‖ ≤
      ‖a‖ * Real.exp (τ * (Real.log (τ / δ) - 1) + δ * (1 + ∑ i, |(k i : ℝ)|)) / γ := by
  sorry

/-- The homological right inverse in exponentially weighted Fourier ℓ¹. -/
theorem kam_weighted_fourier_right_inverse {n : ℕ}
    (k : ℕ → Fin n → ℤ) (a : ℕ → ℂ) (ω : Fin n → ℝ)
    (ρ δ γ τ : ℝ) (hδ : 0 < δ) (hγ : 0 < γ) (hτ : 0 < τ)
    (hSmall : ∀ j, γ / kamLatticeWeight τ (k j) ≤ |kamFrequencyDivisor (k j) ω|)
    (hData : Summable (fun j => ‖a j‖ * Real.exp (ρ * ∑ i, |(k j i : ℝ)|))) :
    ∃ u : ℕ → ℂ,
      (∀ j, u j * ((kamFrequencyDivisor (k j) ω : ℂ) * Complex.I) = a j) ∧
      Summable (fun j => ‖u j‖ * Real.exp ((ρ - δ) * ∑ i, |(k j i : ℝ)|)) ∧
      (∑' j, ‖u j‖ * Real.exp ((ρ - δ) * ∑ i, |(k j i : ℝ)|)) ≤
        (Real.exp (τ * (Real.log (τ / δ) - 1) + δ) / γ) *
          (∑' j, ‖a j‖ * Real.exp (ρ * ∑ i, |(k j i : ℝ)|)) := by
  sorry

end Coelestis.ClassicalMechanics
