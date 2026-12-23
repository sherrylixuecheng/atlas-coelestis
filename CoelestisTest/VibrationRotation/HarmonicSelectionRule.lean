import Coelestis.VibrationRotation.HarmonicSelectionRule

/-!
# Harmonic vibrational selection rule: tests

Non-vacuity: a unit-mass, unit-frequency oscillator, a nonzero dipole slope and two distinct
levels satisfy every hypothesis of `dipoleMatrixElement_ne_zero_iff` together.
Known answer: diagonal coordinate matrix elements vanish, `⟨n|x|n⟩ = 0`, because `ψ_n` has
parity `(-1)^n` and `x` is odd; this agrees with the `δ_{m,n±1}` pattern at `m = n`.
-/

set_option autoImplicit false

namespace CoelestisTest.VibrationRotation

open Coelestis.VibrationRotation MeasureTheory

/-- A concrete oscillator with unit mass and unit angular frequency. -/
private noncomputable def unitOscillator : QuantumMechanics.OneDimension.HarmonicOscillator :=
  ⟨1, 1, one_pos, one_pos⟩

/-- Non-vacuity: the hypotheses of the infrared selection rule hold together. -/
example : ∃ (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (_μ₀ μ₁ : ℝ) (m n : ℕ),
    0 < Q.m ∧ 0 < Q.ω ∧ μ₁ ≠ 0 ∧ m ≠ n :=
  ⟨unitOscillator, 0, 1, 1, 0, one_pos, one_pos, one_ne_zero, one_ne_zero⟩

/-- Known answer: the diagonal coordinate matrix element vanishes by parity. -/
private theorem positionMatrixElement_diag
    (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (n : ℕ) :
    positionMatrixElement Q n n = 0 := by
  have hPar : ∀ x : ℝ, Q.eigenfunction n (-x) = (-1) ^ n * Q.eigenfunction n x := fun x => by
    have h := congrFun (Q.eigenfunction_parity n) x
    simpa [QuantumMechanics.OneDimension.HilbertSpace.parityOperator] using h
  have hOdd : ∀ x : ℝ,
      starRingEnd ℂ (Q.eigenfunction n (-x)) * (((-x : ℝ) : ℂ) * Q.eigenfunction n (-x)) =
        -(starRingEnd ℂ (Q.eigenfunction n x) * ((x : ℂ) * Q.eigenfunction n x)) := fun x => by
    rw [hPar x]
    simp only [map_mul, map_pow, map_neg, map_one,
      QuantumMechanics.OneDimension.HarmonicOscillator.eigenfunction_conj]
    have hSq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    push_cast
    linear_combination (-(x : ℂ) * Q.eigenfunction n x * Q.eigenfunction n x) * hSq
  have hInt := integral_neg_eq_self
    (fun x : ℝ => starRingEnd ℂ (Q.eigenfunction n x) * ((x : ℂ) * Q.eigenfunction n x))
    (volume : Measure ℝ)
  simp only [hOdd, integral_neg] at hInt
  unfold positionMatrixElement
  have h2 : (2 : ℂ) * ∫ x : ℝ, starRingEnd ℂ (Q.eigenfunction n x) *
      ((x : ℂ) * Q.eigenfunction n x) = 0 := by
    linear_combination -hInt
  simpa using h2

/-- The selection rule applied to the unit oscillator with `μ₀ = 0`, `μ₁ = 1`: the fundamental
`0 → 1` is allowed. -/
example : dipoleMatrixElement unitOscillator 0 1 1 0 ≠ 0 :=
  (dipoleMatrixElement_ne_zero_iff unitOscillator 0 1 1 0 one_ne_zero one_ne_zero).mpr
    (Or.inl rfl)

/-- The overtone `0 → 3` is forbidden in the harmonic, linear-dipole model. -/
example : dipoleMatrixElement unitOscillator 0 1 3 0 = 0 := by
  by_contra h
  rcases (dipoleMatrixElement_ne_zero_iff unitOscillator 0 1 3 0 one_ne_zero (by decide)).mp h
    with h' | h' <;> omega

/-- The closed form agrees with the parity argument on the diagonal (`n = 2`). -/
example : positionMatrixElement unitOscillator 2 2 = 0 := by
  rw [positionMatrixElement_eq]
  norm_num

end CoelestisTest.VibrationRotation
