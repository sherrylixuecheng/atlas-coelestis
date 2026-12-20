import Mathlib

/-!
# Hildebrand solubility parameters and the Scatchard–Hildebrand mixing energy (TH-12 extension)

**Theory.** In the Scatchard–Hildebrand model of a binary liquid mixture the cohesive energy
density of a pure liquid is `c = ΔU_vap / V_m` (energy of vaporization per molar volume) and its
Hildebrand solubility parameter is `δ = √c`. The cohesive energy of the mixture is a pairwise sum
weighted by volume fractions, and the unlike-pair cohesive energy density is the geometric mean
`c₁₂ = √(c₁₁ c₂₂)`. The energy of mixing at constant total volume is then
`ΔU_mix = V φ₁ φ₂ (δ₁ - δ₂)²`, so the regular-solution interaction parameter per unit volume is
`(δ₁ - δ₂)²`.

**Setting and model definitions** (all in this file, nothing hidden):
* `cohesiveEnergyDensity ΔU Vm = ΔU / Vm`, `solubilityParameter c = √c`;
* `geometricMeanCross c₁₁ c₂₂ = √(c₁₁ c₂₂)` (Berthelot geometric-mean rule);
* `pureCohesiveEnergy V φ₁ φ₂ c₁₁ c₂₂ = V (φ₁ c₁₁ + φ₂ c₂₂)`: the separate pure liquids, of
  volumes `φ₁ V` and `φ₂ V`;
* `mixtureCohesiveEnergy V φ₁ φ₂ c₁₁ c₂₂ c₁₂ = V (φ₁² c₁₁ + 2 φ₁ φ₂ c₁₂ + φ₂² c₂₂)`: random
  pairwise contacts weighted by volume fractions, no volume change on mixing;
* `mixingEnergy = pureCohesiveEnergy - mixtureCohesiveEnergy`, the internal energy of the mixture
  minus that of the separated liquids (internal energy is minus the cohesive energy).

**Assumptions** (explicit hypotheses): volume fractions sum to one, `φ₁ + φ₂ = 1`; cohesive energy
densities are nonnegative, `0 ≤ c₁₁`, `0 ≤ c₂₂` (needed for real `√`); for the sign and the
equality case, `0 ≤ V`, `0 ≤ φᵢ` (respectively `0 < V`, `0 < φᵢ`).

**Results.**
* `mixingEnergy_eq`: for any cross term `c₁₂`, `ΔU_mix = V φ₁ φ₂ (c₁₁ + c₂₂ - 2 c₁₂)`.
* `hildebrand_mixingEnergy`: with the geometric mean, `ΔU_mix = V φ₁ φ₂ (δ₁ - δ₂)²`.
* `hildebrand_mixingEnergy_nonneg`: `0 ≤ ΔU_mix` (mixing is never exothermic in this model).
* `hildebrand_mixingEnergy_eq_zero_iff`: for `V, φ₁, φ₂ > 0`, `ΔU_mix = 0 ↔ δ₁ = δ₂`.
* `hildebrand_interaction_parameter`: `Ω` satisfies `ΔU_mix = Ω V φ₁ φ₂` for every composition
  and volume iff `Ω = (δ₁ - δ₂)²`.

**Proof sketch.** Substitute `φ₂ = 1 - φ₁` and expand; then `√(c₁₁ c₂₂) = δ₁ δ₂` and `cᵢᵢ = δᵢ²`.

**Not covered.** Entropy of mixing and the Flory–Huggins or regular-solution free energy (see PT-09
and TH-12.1), multicomponent mixtures, Hansen (dispersion/polar/hydrogen-bond) parameters,
deviations from the geometric-mean rule (`c₁₂ = (1 - l₁₂) √(c₁₁ c₂₂)` only through
`mixingEnergy_eq`), volume change on mixing, and any numerical values of `δ`.

Catalogue: extension of TH-12 (Hildebrand solubility parameters). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- Cohesive energy density: energy of vaporization `ΔU` per molar volume `Vm`. -/
noncomputable def cohesiveEnergyDensity (ΔU Vm : ℝ) : ℝ := ΔU / Vm

/-- Hildebrand solubility parameter `δ = √c` of a liquid with cohesive energy density `c`. -/
noncomputable def solubilityParameter (c : ℝ) : ℝ := Real.sqrt c

/-- Geometric-mean (Berthelot) rule for the unlike-pair cohesive energy density. -/
noncomputable def geometricMeanCross (c₁₁ c₂₂ : ℝ) : ℝ := Real.sqrt (c₁₁ * c₂₂)

/-- Total cohesive energy of the two separate pure liquids of volumes `φ₁ V` and `φ₂ V`. -/
def pureCohesiveEnergy (V φ₁ φ₂ c₁₁ c₂₂ : ℝ) : ℝ := V * (φ₁ * c₁₁ + φ₂ * c₂₂)

/-- Cohesive energy of the mixture of volume `V` in the pairwise volume-fraction model. -/
def mixtureCohesiveEnergy (V φ₁ φ₂ c₁₁ c₂₂ c₁₂ : ℝ) : ℝ :=
  V * (φ₁ ^ 2 * c₁₁ + 2 * φ₁ * φ₂ * c₁₂ + φ₂ ^ 2 * c₂₂)

/-- Energy of mixing: internal energy of the mixture minus that of the separate liquids. -/
def mixingEnergy (V φ₁ φ₂ c₁₁ c₂₂ c₁₂ : ℝ) : ℝ :=
  pureCohesiveEnergy V φ₁ φ₂ c₁₁ c₂₂ - mixtureCohesiveEnergy V φ₁ φ₂ c₁₁ c₂₂ c₁₂

/-- Scatchard mixing energy for an arbitrary cross term `c₁₂`:
`ΔU_mix = V φ₁ φ₂ (c₁₁ + c₂₂ - 2 c₁₂)` whenever `φ₁ + φ₂ = 1`. -/
theorem mixingEnergy_eq (V φ₁ φ₂ c₁₁ c₂₂ c₁₂ : ℝ) (hSum : φ₁ + φ₂ = 1) :
    mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ c₁₂ = V * φ₁ * φ₂ * (c₁₁ + c₂₂ - 2 * c₁₂) := by
  have hφ₂ : φ₂ = 1 - φ₁ := by linarith
  subst hφ₂
  unfold mixingEnergy pureCohesiveEnergy mixtureCohesiveEnergy
  ring

/-- Hildebrand's formula: with the geometric-mean cross term,
`ΔU_mix = V φ₁ φ₂ (δ₁ - δ₂)²`. -/
theorem hildebrand_mixingEnergy (V φ₁ φ₂ c₁₁ c₂₂ : ℝ) (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂)
    (hSum : φ₁ + φ₂ = 1) :
    mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ (geometricMeanCross c₁₁ c₂₂)
      = V * φ₁ * φ₂ * (solubilityParameter c₁₁ - solubilityParameter c₂₂) ^ 2 := by
  rw [mixingEnergy_eq V φ₁ φ₂ c₁₁ c₂₂ _ hSum]
  unfold geometricMeanCross solubilityParameter
  rw [Real.sqrt_mul hc₁₁ c₂₂]
  have h₁ := Real.sq_sqrt hc₁₁
  have h₂ := Real.sq_sqrt hc₂₂
  linear_combination (-(V * φ₁ * φ₂)) * h₁ + (-(V * φ₁ * φ₂)) * h₂

/-- The Scatchard–Hildebrand mixing energy is nonnegative. -/
theorem hildebrand_mixingEnergy_nonneg (V φ₁ φ₂ c₁₁ c₂₂ : ℝ) (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂)
    (hSum : φ₁ + φ₂ = 1) (hV : 0 ≤ V) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) :
    0 ≤ mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ (geometricMeanCross c₁₁ c₂₂) := by
  rw [hildebrand_mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ hc₁₁ hc₂₂ hSum]
  exact mul_nonneg (mul_nonneg (mul_nonneg hV hφ₁) hφ₂) (sq_nonneg _)

/-- For a genuine mixture (`V, φ₁, φ₂ > 0`) the mixing energy vanishes iff the two solubility
parameters are equal. -/
theorem hildebrand_mixingEnergy_eq_zero_iff (V φ₁ φ₂ c₁₁ c₂₂ : ℝ) (hc₁₁ : 0 ≤ c₁₁)
    (hc₂₂ : 0 ≤ c₂₂) (hSum : φ₁ + φ₂ = 1) (hV : 0 < V) (hφ₁ : 0 < φ₁) (hφ₂ : 0 < φ₂) :
    mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ (geometricMeanCross c₁₁ c₂₂) = 0 ↔
      solubilityParameter c₁₁ = solubilityParameter c₂₂ := by
  rw [hildebrand_mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ hc₁₁ hc₂₂ hSum]
  have hPos : V * φ₁ * φ₂ ≠ 0 := (mul_pos (mul_pos hV hφ₁) hφ₂).ne'
  rw [mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hPos
    · exact h
  · intro h
    exact Or.inr h

/-- The regular-solution interaction parameter per unit volume: `ΔU_mix = Ω V φ₁ φ₂` for every
volume and composition iff `Ω = (δ₁ - δ₂)²`. -/
theorem hildebrand_interaction_parameter (c₁₁ c₂₂ Ω : ℝ) (hc₁₁ : 0 ≤ c₁₁) (hc₂₂ : 0 ≤ c₂₂) :
    (∀ V φ₁ φ₂ : ℝ, φ₁ + φ₂ = 1 →
        mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ (geometricMeanCross c₁₁ c₂₂) = Ω * V * φ₁ * φ₂) ↔
      Ω = (solubilityParameter c₁₁ - solubilityParameter c₂₂) ^ 2 := by
  constructor
  · intro h
    have hHalf := h 1 (1 / 2) (1 / 2) (by norm_num)
    rw [hildebrand_mixingEnergy 1 (1 / 2) (1 / 2) c₁₁ c₂₂ hc₁₁ hc₂₂ (by norm_num)] at hHalf
    linear_combination (-4 : ℝ) * hHalf
  · intro hΩ V φ₁ φ₂ hSum
    rw [hildebrand_mixingEnergy V φ₁ φ₂ c₁₁ c₂₂ hc₁₁ hc₂₂ hSum, hΩ]
    ring

end Coelestis.Thermodynamics
