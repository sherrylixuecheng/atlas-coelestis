import Coelestis.Thermodynamics.CoolingPowerBathFamily

set_option autoImplicit false
open Finset
namespace Coelestis.Thermodynamics

/-! Known answers. -/

/-- `c₀ = 2α (2α/β)^{ν/(1-ν)}` at `α = 1`, `β = 2`, `ν = 1/2`: `2 · 1^1 = 2`. -/
example : moPowerBathRate 1 2 (1 / 2) = 2 := by
  norm_num [moPowerBathRate]

/-- Level `k = 2` of the bath with `α = V = 1`, `ν = 1/2` sits at `(ln 2)²`. -/
example : moPowerBathEnergy 1 1 (1 / 2) 2 2 = Real.log 2 ^ 2 := by
  norm_num [moPowerBathEnergy, Real.rpow_two]

/-- Radiation exponent: `ν = 2/3` gives `ν/(1-ν) = 2`. -/
example : ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1) / (1 - ((2 : ℕ) : ℝ) / ((2 : ℕ) + 1)) = 2 := by
  rw [mo_radiation_exponent_ratio]; norm_num

/-! Family witnesses for `ν = 1/3` and `ν = 2/3` (`D = 2`), all other parameters `1`. -/

example : Real.exp (moPowerEntropy 1 1 (1 / 3) (moPowerThreshold 1 1 (1 / 3) 1 1)) ≤
      moBathCount (moPowerBathEnergy 1 1 (1 / 3) (moBathCutoff 1)) (moPowerThreshold 1 1 (1 / 3) 1 1) ∧
    (moBathCount (moPowerBathEnergy 1 1 (1 / 3) (moBathCutoff 1))
        (moPowerThreshold 1 1 (1 / 3) 1 1 + 1) : ℝ) ≤
      2 * Real.exp (moPowerEntropy 1 1 (1 / 3) (moPowerThreshold 1 1 (1 / 3) 1 1 + 1)) ∧
    Real.log (moBathPartition 1 (moPowerBathEnergy 1 1 (1 / 3) (moBathCutoff 1))) ≤
      (moPowerBathRate 1 1 (1 / 3) + Real.log 3) * 1 :=
  mo_power_bath_family one_pos one_pos (by norm_num) (by norm_num) le_rfl one_pos one_pos
    (by
      rw [one_mul]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num))

example := mo_radiation_bath_family (α := 1) (β := 1) (V := 1) (δ := 1) (ℓ := 1) 2 (by norm_num)
  rfl one_pos one_pos le_rfl one_pos one_pos (by norm_num)

/-! The witness of `mo_radiation_witness_hypotheses` feeds the round-4 eventual radiation time
law `mo_radiation_eventual_time_bound` for every `D ≥ 1` and every `t ≥ t₁`; the stochasticity
of the identity protocol and `G ≠ ∅` are checked here. -/

example (D : ℕ) (hD : 1 ≤ D) : ∃ t₁ : ℝ, ∀ t : ℝ, t₁ ≤ t →
    1 / (2 * 1 * 1 ^ D *
        (2 * Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2)) * 1 /
          Real.log (2 * Fintype.card (Fin 6) / (3 * moWitnessGround.card * 2))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ 1 := by
  obtain ⟨t₁, -, h⟩ := mo_radiation_witness_hypotheses D hD
  refine ⟨t₁, fun t ht => ?_⟩
  have h' := h t ht
  dsimp only at h'
  obtain ⟨hlamMin, hlam, hGround, hGap, hTop, hWork, hFinal, hα, hJw, hdg, hLow, hUp, ht0, hVol,
    hWT, hJT, hc, hlogZ, hV₀V, hGrow, ht₀⟩ := h'
  exact mo_radiation_eventual_time_bound moWitnessEps _ moWitnessLam moWitnessGround 1 D hD rfl
    one_pos one_pos one_pos hlamMin hlam
    (fun y x => by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    (fun y => by simp [Matrix.one_apply])
    (fun x => by simp [Matrix.one_apply, eq_comm])
    ⟨0, by simp [moWitnessGround]⟩ hGround hGap hTop hWork hFinal hα hJw two_pos hdg rfl hLow hUp
    ht0 one_pos one_pos hVol hWT hJT hc hlogZ one_pos hV₀V one_pos hGrow ht₀

end Coelestis.Thermodynamics
