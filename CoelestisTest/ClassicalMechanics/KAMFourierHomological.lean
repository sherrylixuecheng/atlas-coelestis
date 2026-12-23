import Coelestis.ClassicalMechanics.KAMFourierHomological

/-!
Tests for CM-14 (Fourier homological equation).

Non-vacuity: on the one-torus with frequency ω = 1, the modes k_j = j + 1 and
coefficients a_j = 2⁻ʲ satisfy the Diophantine bound with γ = 1, τ = 0, and both
summability hypotheses, so `kam_fourier_homological_equation` applies to an
infinite non-resonant Fourier series.
Known answers: the divisor, the lattice weight and the phase at θ = 0.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.ClassicalMechanics

/-- Mode `j` is the lattice vector `j + 1` on the one-torus. -/
private def kamTestMode (j : ℕ) : Fin 1 → ℤ := fun _ => (j : ℤ) + 1

/-- Unit frequency on the one-torus. -/
private def kamTestOmega : Fin 1 → ℝ := fun _ => 1

/-- Geometrically decaying Fourier coefficients `2⁻ʲ`. -/
private noncomputable def kamTestCoeff (j : ℕ) : ℂ := (((2 : ℝ)⁻¹ ^ j : ℝ) : ℂ)

private lemma kamTestCoeff_norm (j : ℕ) : ‖kamTestCoeff j‖ = (2 : ℝ)⁻¹ ^ j := by
  rw [kamTestCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j)]

private lemma kamTestWeight_zero (k : Fin 1 → ℤ) : kamLatticeWeight 0 k = 1 := by
  unfold kamLatticeWeight
  exact Real.rpow_zero _

private lemma kamTestDivisor (j : ℕ) :
    kamFrequencyDivisor (kamTestMode j) kamTestOmega = (j : ℝ) + 1 := by
  simp [kamFrequencyDivisor, kamTestMode, kamTestOmega]

private lemma kamTestSmallDivisor (j : ℕ) :
    (1 : ℝ) / kamLatticeWeight 0 (kamTestMode j) ≤
      |kamFrequencyDivisor (kamTestMode j) kamTestOmega| := by
  rw [kamTestWeight_zero, kamTestDivisor, div_one,
    abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma kamTestFourier : Summable (fun j => ‖kamTestCoeff j‖) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).congr
    fun j => (kamTestCoeff_norm j).symm

private lemma kamTestWeighted :
    Summable (fun j => ‖kamTestCoeff j‖ * kamLatticeWeight 0 (kamTestMode j) / 1) :=
  kamTestFourier.congr fun j => by rw [kamTestWeight_zero, mul_one, div_one]

-- Non-vacuity witness: every hypothesis of the headline theorem is discharged
-- for an infinite non-resonant series on the one-torus.
example (θ : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑' j : ℕ,
      (kamTestCoeff j / ((kamFrequencyDivisor (kamTestMode j) kamTestOmega : ℂ) * I)) *
        kamFourierPhase (kamTestMode j) (fun i => θ i + s * kamTestOmega i))
      (∑' j : ℕ, kamTestCoeff j *
        kamFourierPhase (kamTestMode j) (fun i => θ i + t * kamTestOmega i)) t :=
  kam_fourier_homological_equation kamTestMode kamTestCoeff θ kamTestOmega 1 0 one_pos
    kamTestSmallDivisor kamTestFourier kamTestWeighted t

-- Known answer: the divisor k·ω for k = (2, -3), ω = (1, 1) is -1.
example : kamFrequencyDivisor ![(2 : ℤ), -3] ![(1 : ℝ), 1] = -1 := by
  norm_num [kamFrequencyDivisor, Fin.sum_univ_two]

-- Known answer: the lattice weight (1 + |2| + |-3|)^1 is 6.
example : kamLatticeWeight 1 ![(2 : ℤ), -3] = 6 := by
  norm_num [kamLatticeWeight, Fin.sum_univ_two]

-- Known answer: every Fourier wave equals 1 at the origin of the torus.
example (k : Fin 2 → ℤ) : kamFourierPhase k 0 = 1 := by
  simp [kamFourierPhase]

end Coelestis.ClassicalMechanics
