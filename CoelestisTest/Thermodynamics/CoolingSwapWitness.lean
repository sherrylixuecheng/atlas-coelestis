import Coelestis.Thermodynamics.CoolingSwapWitness

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-! Known answers. -/

/-- The transposition `0 ↔ 1` on `Fin 3` moves `0` to `1` and fixes `2`. -/
example : moSwapMatrix (0 : Fin 3) 1 1 0 = 1 ∧ moSwapMatrix (0 : Fin 3) 1 2 2 = 1 ∧
    moSwapMatrix (0 : Fin 3) 1 0 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [moSwapMatrix, Equiv.swap_apply_def]

/-- `T'(1/2) = 1/ln 5`. -/
example : moWitnessTemp (1 / 2) = 1 / Real.log 5 := by
  norm_num [moWitnessTemp]

/-- The initial Gibbs value of the witness is `5e^{-1}/(1 + 5e^{-1})`, and the excited population
`1/2` lies below it, so `T'(1/2) = 1/ln 5 ∈ (0,1)` reproduces it. -/
example : 0 < moWitnessTemp (1 / 2) ∧ moWitnessTemp (1 / 2) < 1 ∧
    moGibbsExcited moWitnessEps moWitnessGround (moWitnessTemp (1 / 2)) = 1 / 2 := by
  refine mo_witness_temp_spec (by norm_num) ?_
  rw [mo_witness_gibbs_excited, lt_div_iff₀ (by positivity)]
  have he : Real.exp (-1 / 1) = (Real.exp 1)⁻¹ := by rw [div_one, Real.exp_neg]
  rw [he]
  have h1 : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show (1 : ℝ) / 2 * (1 + 5 * (Real.exp 1)⁻¹) = (Real.exp 1 + 5) / (2 * Real.exp 1) by
      field_simp,
    show 5 * (Real.exp 1)⁻¹ = 10 / (2 * Real.exp 1) by field_simp; ring,
    div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-- The round-4 prefactor at `D = 1` on this witness is `1/8`. -/
example (ℓ : ℝ) (hℓ : 0 < ℓ) :
    1 / (2 * 1 * 1 ^ (1 : ℕ) * (2 * ℓ * 1 / ℓ) ^ (((1 : ℕ) : ℝ) + 1)) = 1 / 8 := by
  rw [show 2 * ℓ * 1 / ℓ = 2 by field_simp]
  norm_num

/-! Joint witness: at `D = 1`, for all large `t`, a doubly stochastic transposition within the
work cap `t - 1` cools the system strictly below its initial temperature `1`, and the eventual
radiation time law bounds the final temperature from below. -/

example : ∃ t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t → ∃ T' : ℝ,
    1 / (2 * 1 * 1 ^ (1 : ℕ) *
        (2 * Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2)) * 1 /
          Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) ^
          (((1 : ℕ) : ℝ) + 1)) * t ^ (-(2 * ((1 : ℕ) : ℝ) + 1)) ≤ T' ∧ 0 < T' ∧ T' < 1 := by
  obtain ⟨t₁, -, h⟩ := mo_radiation_cooling_witness 1 le_rfl
  refine ⟨t₁, fun t ht => ?_⟩
  have h' := h t ht
  dsimp only at h'
  obtain ⟨-, -, -, -, -, hT0, hT1, -, hBound⟩ := h'
  exact ⟨_, hBound, hT0, hT1⟩

end Coelestis.Thermodynamics
