import Coelestis.QuantumFoundations.VirialByScaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for the dilation virial theorem (QM-05 extension) -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations

/-- Known answer: the Coulomb-type profile `γ² − 2γ` (`T = 1`, `V = −2`, `k = −1`) vanishes at
`γ = 2`. -/
example : dilationEnergy 1 (-2) (-1) 2 = 0 := by
  simp only [dilationEnergy, neg_neg, Real.rpow_one]
  norm_num

/-- Non-vacuity: `T = 1`, `V = −2`, `k = −1` (a hydrogen-like virial pair) minimizes over all
dilations, since `γ² − 2γ ≥ −1`. -/
private theorem coulomb_like_minimizer :
    ∀ γ : ℝ, 0 < γ → dilationEnergy 1 (-2) (-1) 1 ≤ dilationEnergy 1 (-2) (-1) γ := by
  intro γ _
  simp only [dilationEnergy, neg_neg, Real.rpow_one]
  nlinarith [sq_nonneg (γ - 1)]

/-- The headline theorem on the witness reproduces `2T = −V` and `E = V/2`. -/
example : 2 * (1 : ℝ) = -1 * (-2) ∧ (1 : ℝ) + -2 = (1 + -1 / 2) * (-2) :=
  virial_of_dilation_minimizer coulomb_like_minimizer

/-- Non-vacuity of the scaling-family hypotheses: the harmonic profile `γ² + γ⁻²` (`k = 2`)
is minimal at `γ = 1` over `γ > 0`. -/
private theorem harmonic_family_minimizer :
    ∀ γ : ℝ, 0 < γ → (1 : ℝ) ^ 2 + (1 : ℝ) ^ (-(2 : ℝ)) ≤ γ ^ 2 + γ ^ (-(2 : ℝ)) := by
  intro γ hγ
  have hInv : γ ^ (-(2 : ℝ)) = (γ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hγ.le, Real.rpow_two]
  have hNe : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
  have hMul : γ ^ 2 * (γ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hNe
  have hKey : γ ^ 2 + (γ ^ 2)⁻¹ - 2 = (γ ^ 2 - 1) ^ 2 * (γ ^ 2)⁻¹ := by
    linear_combination (2 - γ ^ 2) * hMul
  have hNonneg : 0 ≤ (γ ^ 2 - 1) ^ 2 * (γ ^ 2)⁻¹ := by positivity
  rw [Real.one_rpow, one_pow, hInv]
  linarith

/-- Scaling-family form on the harmonic witness `Tf γ = γ²`, `Vf γ = γ⁻²` (`k = 2`): the
virial theorem gives `T = V` at the minimum. -/
example : (fun γ : ℝ => γ ^ 2) 1 = (fun γ : ℝ => γ ^ (-(2 : ℝ))) 1 := by
  have hFam := virial_of_scaling_family (Tf := fun γ : ℝ => γ ^ 2)
    (Vf := fun γ : ℝ => γ ^ (-(2 : ℝ))) (k := 2)
    (fun γ _ => by simp)
    (fun γ _ => by simp)
    harmonic_family_minimizer
  have hTwice := hFam.1
  linarith

end CoelestisTest.QuantumFoundations
