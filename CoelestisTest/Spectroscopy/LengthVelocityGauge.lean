import Coelestis.Spectroscopy.LengthVelocityGauge

/-!
# Tests for SP-25 · length–velocity gauge equivalence (extension of SP-06)

Model: a two-level system `H = diagonal (0, Δ)` with the complex Hermitian observable
`x = [[0, −i], [i, 0]]`, so `⟨1|x|0⟩ = i` and conjugation matters.

1. **Known answer for `p`** (direct matrix expansion, without `lie_diagonal_apply`):
   `⟨1|p|0⟩ = (i m/ħ)(Δ · i − i · 0) = −m Δ/ħ`.
2. **Known answers for both forms**: `f^v = 2 (mΔ/ħ)²/(mΔ) = 2mΔ/ħ²` and
   `f^L = (2m/ħ²) Δ |i|² = 2mΔ/ħ²`, each computed from its definition.
3. **The hypotheses can hold together** (`trk_sum_rule_velocity` is not vacuous): with
   `m = ħ = 1`, `Δ = 1/2`, `x` is Hermitian, level `0` is non-degenerate and
   `⟨0|[x,[H,x]]|0⟩ = 2 Δ |i|² = 1 = ħ²/m`; then `f^v_1 = 1`.
4. `p` is Hermitian (`velocityMomentum_isHermitian`).
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy.Test.LengthVelocityGauge

open Matrix Coelestis.Spectroscopy

/-- A complex Hermitian observable on two levels. -/
private def xC : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Two levels `0` and `Δ`. -/
private noncomputable def twoLevel (Δ : ℝ) : Fin 2 → ℝ := ![0, Δ]

private theorem xC_hermitian : xC.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xC, conjTranspose_apply]

private lemma xC_10 : xC 1 0 = Complex.I := by simp [xC]

private lemma twoLevel_0 (Δ : ℝ) : twoLevel Δ 0 = 0 := by simp [twoLevel]

private lemma twoLevel_1 (Δ : ℝ) : twoLevel Δ 1 = Δ := by simp [twoLevel]

/-- Test 1: known answer `⟨1|p|0⟩ = −m Δ/ħ`, by direct expansion of `(i m/ħ)(Hx − xH)`. -/
private theorem p_10 (m ħ Δ : ℝ) :
    velocityMomentum m ħ (twoLevel Δ) xC 1 0 = -((m * Δ / ħ : ℝ) : ℂ) := by
  simp only [velocityMomentum, Matrix.smul_apply, Ring.lie_def, Matrix.sub_apply, diagonal_mul,
    mul_diagonal, smul_eq_mul, xC_10, twoLevel_0, twoLevel_1]
  push_cast
  linear_combination ((m : ℂ) * Δ / ħ) * Complex.I_sq

/-- Test 2: both forms give `2mΔ/ħ²` for the transition `0 → 1`, each from its definition. -/
example (m ħ Δ : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hΔ : Δ ≠ 0) :
    velocityOscillatorStrength m (twoLevel Δ) (velocityMomentum m ħ (twoLevel Δ) xC) 0 1 =
        2 * m * Δ / ħ ^ 2 ∧
      oscillatorStrength m ħ (twoLevel Δ) xC 0 1 = 2 * m * Δ / ħ ^ 2 := by
  constructor
  · rw [velocityOscillatorStrength, p_10, Complex.normSq_neg, Complex.normSq_ofReal, twoLevel_0,
      twoLevel_1]
    field_simp
    ring
  · rw [oscillatorStrength, xC_10, Complex.normSq_I, twoLevel_0, twoLevel_1]
    ring

/-- Test 3: the hypotheses of `trk_sum_rule_velocity` hold together at `m = ħ = 1`, `Δ = 1/2`,
and the velocity-form strength of the only transition is `1`. -/
example : xC.IsHermitian ∧ (∀ n : Fin 2, n ≠ 0 → twoLevel (1 / 2) n ≠ twoLevel (1 / 2) 0) ∧
    ⁅xC, ⁅diagonal (fun n => (twoLevel (1 / 2) n : ℂ)), xC⁆⁆ 0 0 = ((1 ^ 2 / 1 : ℝ) : ℂ) ∧
    ∑ n ∈ (Finset.univ : Finset (Fin 2)).erase 0,
      velocityOscillatorStrength 1 (twoLevel (1 / 2)) (velocityMomentum 1 1 (twoLevel (1 / 2)) xC)
        0 n = 1 := by
  have hNondeg : ∀ n : Fin 2, n ≠ 0 → twoLevel (1 / 2) n ≠ twoLevel (1 / 2) 0 := by
    intro n hn
    fin_cases n
    · exact absurd rfl hn
    · norm_num [twoLevel]
  have hTRK : ⁅xC, ⁅diagonal (fun n => (twoLevel (1 / 2) n : ℂ)), xC⁆⁆ 0 0 =
      ((1 ^ 2 / 1 : ℝ) : ℂ) := by
    rw [doubleCommutator_apply_self _ _ xC_hermitian]
    congr 1
    have huniv : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [huniv, Finset.sum_singleton, xC_10, Complex.normSq_I, twoLevel_0, twoLevel_1]
    norm_num
  exact ⟨xC_hermitian, hNondeg, hTRK,
    trk_sum_rule_velocity 1 1 one_ne_zero one_ne_zero _ _ xC_hermitian 0 hNondeg hTRK⟩

/-- Test 4: the momentum of the complex observable is Hermitian. -/
example (m ħ Δ : ℝ) : (velocityMomentum m ħ (twoLevel Δ) xC).IsHermitian :=
  velocityMomentum_isHermitian m ħ _ xC xC_hermitian

end Coelestis.Spectroscopy.Test.LengthVelocityGauge
