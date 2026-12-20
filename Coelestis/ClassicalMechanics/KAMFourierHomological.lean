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
  have hArg : HasDerivAt (fun s : ℝ => ∑ i, (k i : ℝ) * (θ i + s * ω i))
      (kamFrequencyDivisor k ω) t := by
    unfold kamFrequencyDivisor
    refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
    simpa [id, mul_one, one_mul] using
      ((((hasDerivAt_id t).mul_const (ω i)).const_add (θ i)).const_mul (k i : ℝ))
  simpa [kamFourierPhase] using (hArg.ofReal_comp.mul_const I).cexp

/-- Diophantine inversion bounds a Fourier coefficient after dividing by its
directional divisor. -/
theorem kam_homological_coefficient_bound {n : ℕ} (k : Fin n → ℤ) (ω : Fin n → ℝ)
    (a : ℂ) (γ τ : ℝ) (hγ : 0 < γ)
    (hSmallDivisor : γ / kamLatticeWeight τ k ≤ |kamFrequencyDivisor k ω|) :
    ‖a / ((kamFrequencyDivisor k ω : ℂ) * I)‖ ≤
      ‖a‖ * kamLatticeWeight τ k / γ := by
  have hW : 0 < kamLatticeWeight τ k := by
    unfold kamLatticeWeight
    positivity
  have hDiv : 0 < γ / kamLatticeWeight τ k := div_pos hγ hW
  rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖a‖ / (γ / kamLatticeWeight τ k) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hDiv hSmallDivisor
    _ = _ := by rw [div_div_eq_mul_div]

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
  constructor
  · have h := kam_phase_directional_derivative k θ ω t
    have hw : 0 < kamLatticeWeight τ k := by unfold kamLatticeWeight; positivity
    have hd : 0 < γ / kamLatticeWeight τ k := div_pos hγ hw
    have hdiv : 0 < |kamFrequencyDivisor k ω| := hd.trans_le hSmallDivisor
    have hne : (kamFrequencyDivisor k ω : ℂ) * I ≠ 0 := by
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mp hdiv)) I_ne_zero
    convert (h.const_mul (a / ((kamFrequencyDivisor k ω : ℂ) * I))) using 1
    have hd0 : (kamFrequencyDivisor k ω : ℂ) ≠ 0 := by
      intro hz
      apply hne
      simp [hz]
    field_simp [hne]
  · exact kam_homological_coefficient_bound k ω a γ τ hγ hSmallDivisor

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
  have hPhaseNorm (j : ℕ) (s : ℝ) :
      ‖kamFourierPhase (k j) (fun i => θ i + s * ω i)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  have hNonzero (j : ℕ) : (kamFrequencyDivisor (k j) ω : ℂ) * I ≠ 0 := by
    have hW : 0 < kamLatticeWeight τ (k j) := by unfold kamLatticeWeight; positivity
    have ha := (div_pos hγ hW).trans_le (hSmallDivisor j)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mp ha)) I_ne_zero
  refine hasDerivAt_tsum (y₀ := 0)
    (g := fun j s => (a j / ((kamFrequencyDivisor (k j) ω : ℂ) * I)) *
      kamFourierPhase (k j) (fun i => θ i + s * ω i))
    (g' := fun j s => a j * kamFourierPhase (k j) (fun i => θ i + s * ω i))
    hFourier ?_ ?_ ?_ t
  · intro j s
    apply ((kam_phase_directional_derivative (k j) θ ω s).const_mul
      (a j / ((kamFrequencyDivisor (k j) ω : ℂ) * I))).congr_deriv
    let d : ℂ := (kamFrequencyDivisor (k j) ω : ℂ) * I
    let p := kamFourierPhase (k j) (fun i => θ i + s * ω i)
    change (a j / d) * (p * d) = a j * p
    rw [mul_comm p d, ← mul_assoc, div_mul_cancel₀ _ (hNonzero j)]
  · intro j s
    rw [norm_mul, hPhaseNorm, mul_one] <;> exact le_rfl
  · exact hWeighted.of_norm_bounded fun j => by
      rw [norm_mul, hPhaseNorm, mul_one]
      exact kam_homological_coefficient_bound (k j) ω (a j) γ τ hγ (hSmallDivisor j)

end Coelestis.ClassicalMechanics
