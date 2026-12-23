import Coelestis.ClassicalMechanics.KAMWeightedFourierInverse

/-!
CM-14 test for unit divisor and zero forcing.
-/

set_option autoImplicit false

open Coelestis.ClassicalMechanics

example : (2 : ℝ) ^ (1 : ℝ) ≤ Real.exp (1 * (Real.log (1 / 1) - 1) + 1 * 2) :=
  kam_polynomial_width_loss 2 1 1 (by norm_num) (by norm_num) (by norm_num)

namespace Coelestis.ClassicalMechanics

example : ∃ u : ℕ → ℂ, (∀ j, u j * Complex.I = 0) ∧ Summable (fun j => ‖u j‖) := by
  have h := kam_weighted_fourier_right_inverse
    (n := 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num [kamLatticeWeight, kamFrequencyDivisor])
    (by simp)
  obtain ⟨u, hEq, hSum, _⟩ := h
  exact ⟨u, by simpa [kamFrequencyDivisor] using hEq, by simpa using hSum⟩

/-! CM-55: nonzero forcing. On the one-torus with `ω = 1`, modes `k_j = j + 1` and the geometric
spectrum `a_j = 2⁻ʲ` satisfy the Diophantine bound with `γ = 1`, `τ = 1`, and the width-`0`
summability; the inverse loses width `δ = 1`. The solution has a nonzero coefficient. -/

private def wMode (j : ℕ) : Fin 1 → ℤ := fun _ => (j : ℤ) + 1

private def wOmega : Fin 1 → ℝ := fun _ => 1

private noncomputable def wCoeff (j : ℕ) : ℂ := (((2 : ℝ)⁻¹ ^ j : ℝ) : ℂ)

private lemma wCoeff_norm (j : ℕ) : ‖wCoeff j‖ = (2 : ℝ)⁻¹ ^ j := by
  rw [wCoeff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ j)]

private lemma wDivisor (j : ℕ) : kamFrequencyDivisor (wMode j) wOmega = (j : ℝ) + 1 := by
  simp [kamFrequencyDivisor, wMode, wOmega]

private lemma wSmall (j : ℕ) :
    (1 : ℝ) / kamLatticeWeight 1 (wMode j) ≤ |kamFrequencyDivisor (wMode j) wOmega| := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hW : kamLatticeWeight 1 (wMode j) = 1 + ((j : ℝ) + 1) := by
    unfold kamLatticeWeight
    rw [Real.rpow_one]
    simp [wMode, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
  rw [hW, wDivisor, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1),
    div_le_iff₀ (by positivity)]
  nlinarith

private lemma wData :
    Summable (fun j => ‖wCoeff j‖ * Real.exp (0 * ∑ i, |(wMode j i : ℝ)|)) :=
  (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).congr
    fun j => by rw [zero_mul, Real.exp_zero, mul_one, wCoeff_norm]

example : ∃ u : ℕ → ℂ, u 0 ≠ 0 ∧
    (∀ j, u j * ((kamFrequencyDivisor (wMode j) wOmega : ℂ) * Complex.I) = wCoeff j) ∧
    Summable (fun j => ‖u j‖ * Real.exp ((0 - 1) * ∑ i, |(wMode j i : ℝ)|)) := by
  obtain ⟨u, hEq, hSum, _⟩ := kam_weighted_fourier_right_inverse wMode wCoeff wOmega
    0 1 1 1 one_pos one_pos one_pos wSmall wData
  refine ⟨u, fun h0 => ?_, hEq, hSum⟩
  have h := hEq 0
  rw [h0, zero_mul] at h
  have h1 : wCoeff 0 = 1 := by simp [wCoeff]
  rw [h1] at h
  exact zero_ne_one h

end Coelestis.ClassicalMechanics
