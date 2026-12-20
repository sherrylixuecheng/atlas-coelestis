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
  have hQ : 0 < τ / δ := div_pos hτ hδ
  have hLog := Real.log_le_sub_one_of_pos (div_pos hx hQ)
  rw [Real.log_div hx.ne' hQ.ne'] at hLog
  have hScaled := mul_le_mul_of_nonneg_left hLog hτ.le
  have hxRatio : τ * (x / (τ / δ) - 1) = δ * x - τ := by
    field_simp [hτ.ne', hδ.ne'] <;> ring
  rw [hxRatio] at hScaled
  rw [Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr (by linarith)
/-- A coefficient inverse at reduced width has an explicit loss factor. -/
theorem kam_analytic_coefficient_bound {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ)
    (a : ℂ) (γ τ δ : ℝ) (hγ : 0 < γ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hSmall : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) :
    ‖a / ((kamFrequencyDivisor k ω : ℂ) * Complex.I)‖ ≤
      ‖a‖ * Real.exp (τ * (Real.log (τ / δ) - 1) + δ * (1 + ∑ i, |(k i : ℝ)|)) / γ := by
  have h := kam_homological_coefficient_bound k ω a γ τ hγ hSmall
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hγ.le)
  apply kam_polynomial_width_loss _ _ _ _ hτ hδ
  have hsum : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  linarith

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
  let d (j : ℕ) : ℂ := (kamFrequencyDivisor (k j) ω : ℂ) * Complex.I
  let u (j : ℕ) : ℂ := a j / d j
  let L := Real.exp (τ * (Real.log (τ / δ) - 1) + δ) / γ
  have hMode (j : ℕ) : u j * d j = a j := by
    have hWeight : 0 < kamLatticeWeight τ (k j) := by
      unfold kamLatticeWeight
      positivity
    have hNonres : 0 < |kamFrequencyDivisor (k j) ω| :=
      (div_pos hγ hWeight).trans_le (hSmall j)
    exact div_mul_cancel₀ _ (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (abs_pos.mp hNonres)) Complex.I_ne_zero)
  have hComparison (j : ℕ) :
      ‖u j‖ * Real.exp ((ρ - δ) * ∑ i, |(k j i : ℝ)|) ≤
        L * (‖a j‖ * Real.exp (ρ * ∑ i, |(k j i : ℝ)|)) := by
    let K : ℝ := ∑ i, |(k j i : ℝ)|
    calc
      ‖u j‖ * Real.exp ((ρ - δ) * K) ≤
          (‖a j‖ * Real.exp (τ * (Real.log (τ / δ) - 1) + δ * (1 + K)) / γ) *
            Real.exp ((ρ - δ) * K) :=
        mul_le_mul_of_nonneg_right (kam_analytic_coefficient_bound (k j) ω (a j)
          γ τ δ hγ hτ hδ (hSmall j)) (Real.exp_pos _).le
      _ = L * (‖a j‖ * Real.exp (ρ * K)) := by
        dsimp only [L]
        rw [show τ * (Real.log (τ / δ) - 1) + δ * (1 + K) =
          (τ * (Real.log (τ / δ) - 1) + δ) + δ * K by ring,
          Real.exp_add (τ * (Real.log (τ / δ) - 1) + δ) (δ * K),
          show ρ * K = δ * K + (ρ - δ) * K by ring, Real.exp_add (δ * K) ((ρ - δ) * K)]
        ring
  have hScaled := hData.mul_left L
  have hSolution : Summable (fun j => ‖u j‖ * Real.exp ((ρ - δ) * ∑ i, |(k j i : ℝ)|)) :=
    .of_nonneg_of_le (fun _ => by positivity) hComparison hScaled
  refine ⟨u, hMode, hSolution, ?_⟩
  simpa only [← tsum_mul_left] using hSolution.tsum_le_tsum hComparison hScaled

end Coelestis.ClassicalMechanics
