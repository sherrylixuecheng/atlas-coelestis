import BoltzmannGaussian.MaxwellianPower
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
# Critical scaling identities for Track X

These are exact identities for positive `ε` and `0 < γ < 1`.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- The fast-time exponent plus one is the physical-time exponent. -/
theorem criticalExponentAddOne {γ : ℝ} (_hγ : 0 < γ) (hγ1 : γ < 1) :
    γ / (1 - γ) + 1 = 1 / (1 - γ) := by
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  field_simp
  ring

/-- The reciprocal critical exponents multiply to one. -/
theorem reciprocalCriticalExponents {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) :
    ((1 - γ) / γ) * (γ / (1 - γ)) = 1 := by
  have hγne : γ ≠ 0 := ne_of_gt hγ
  have h1γne : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  field_simp

/-- Fast critical time multiplied by `ε` gives the physical critical time. -/
theorem criticalPhysicalTimeIdentity {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ε * ε ^ (γ / (1 - γ)) = ε ^ (1 / (1 - γ)) := by
  calc
    ε * ε ^ (γ / (1 - γ)) =
        ε ^ (1 : ℝ) * ε ^ (γ / (1 - γ)) := by rw [Real.rpow_one]
    _ = ε ^ ((1 : ℝ) + γ / (1 - γ)) := by rw [Real.rpow_add hε]
    _ = ε ^ (1 / (1 - γ)) := by
      congr 1
      rw [add_comm]
      exact criticalExponentAddOne hγ hγ1

/-- The critical velocity scale makes `ε r^(1-γ)` exactly one. -/
theorem criticalVelocityBalance {ε γ : ℝ}
    (hε : 0 < ε) (_hγ : 0 < γ) (hγ1 : γ < 1) :
    ε * (ε ^ (-1 / (1 - γ))) ^ (1 - γ) = 1 := by
  have hden : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  rw [← Real.rpow_mul hε.le]
  have hexp : (-1 / (1 - γ)) * (1 - γ) = (-1 : ℝ) := by field_simp
  rw [hexp, Real.rpow_neg_one]
  exact mul_inv_cancel₀ (ne_of_gt hε)

/-- The reciprocal collision-frequency scale cancels the critical velocity power. -/
theorem criticalFrequencyBalance {ε γ : ℝ} (hε : 0 < ε) :
    ε ^ (γ / (1 - γ)) * (ε ^ (-1 / (1 - γ))) ^ γ = 1 := by
  rw [← Real.rpow_mul hε.le]
  rw [← Real.rpow_add hε]
  have hexp : γ / (1 - γ) + (-1 / (1 - γ)) * γ = 0 := by
    ring
  rw [hexp, Real.rpow_zero]

/-- Two-sided comparability of `ν(r)` with `r^γ` gives the corresponding two-sided
critical fast-time scale. -/
theorem criticalCollisionTimeBounds {ε γ ν c₀ c₁ : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlower : c₀ * (ε ^ (-1 / (1 - γ))) ^ γ ≤ ν)
    (hupper : ν ≤ c₁ * (ε ^ (-1 / (1 - γ))) ^ γ) :
    ε ^ (γ / (1 - γ)) / c₁ ≤ 1 / ν ∧
      1 / ν ≤ ε ^ (γ / (1 - γ)) / c₀ := by
  have hepsq : 0 ≤ ε ^ (γ / (1 - γ)) := (Real.rpow_pos_of_pos hε _).le
  constructor
  · rw [div_le_div_iff₀ hc₁ hν]
    have hmul := mul_le_mul_of_nonneg_left hupper hepsq
    have heq : ε ^ (γ / (1 - γ)) *
        (c₁ * (ε ^ (-1 / (1 - γ))) ^ γ) = c₁ := by
      calc
        _ = c₁ * (ε ^ (γ / (1 - γ)) *
            (ε ^ (-1 / (1 - γ))) ^ γ) := by ring
        _ = c₁ := by rw [criticalFrequencyBalance hε, mul_one]
    simpa using hmul.trans_eq heq
  · rw [div_le_div_iff₀ hν hc₀]
    have hmul := mul_le_mul_of_nonneg_left hlower hepsq
    have heq : ε ^ (γ / (1 - γ)) *
        (c₀ * (ε ^ (-1 / (1 - γ))) ^ γ) = c₀ := by
      calc
        _ = c₀ * (ε ^ (γ / (1 - γ)) *
            (ε ^ (-1 / (1 - γ))) ^ γ) := by ring
        _ = c₀ := by rw [criticalFrequencyBalance hε, mul_one]
    simpa using heq.symm.le.trans hmul

/-- The same two-sided comparison on physical time after multiplying by `ε`. -/
theorem criticalPhysicalTimeBounds {ε γ ν c₀ c₁ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hν : 0 < ν) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlower : c₀ * (ε ^ (-1 / (1 - γ))) ^ γ ≤ ν)
    (hupper : ν ≤ c₁ * (ε ^ (-1 / (1 - γ))) ^ γ) :
    ε ^ (1 / (1 - γ)) / c₁ ≤ ε / ν ∧
      ε / ν ≤ ε ^ (1 / (1 - γ)) / c₀ := by
  obtain ⟨hl, hu⟩ := criticalCollisionTimeBounds hε hν hc₀ hc₁ hlower hupper
  constructor
  · have h := mul_le_mul_of_nonneg_left hl hε.le
    calc
      ε ^ (1 / (1 - γ)) / c₁ = ε * (ε ^ (γ / (1 - γ)) / c₁) := by
        rw [← criticalPhysicalTimeIdentity hε hγ hγ1]
        ring
      _ ≤ ε * (1 / ν) := h
      _ = ε / ν := by ring
  · have h := mul_le_mul_of_nonneg_left hu hε.le
    calc
      ε / ν = ε * (1 / ν) := by ring
      _ ≤ ε * (ε ^ (γ / (1 - γ)) / c₀) := h
      _ = ε ^ (1 / (1 - γ)) / c₀ := by
        rw [← criticalPhysicalTimeIdentity hε hγ hγ1]
        ring

/-- Exact identity behind the supercritical localization condition. -/
theorem supercriticalTranslationIdentity {ε θ γ : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ) (hγ : 0 < γ) (hγ1 : γ < 1) :
    ε * θ ^ (-((1 - γ) / γ)) =
      (ε ^ (γ / (1 - γ)) / θ) ^ ((1 - γ) / γ) := by
  rw [Real.div_rpow (Real.rpow_pos_of_pos hε _).le hθ.le]
  rw [← Real.rpow_mul hε.le]
  have hprod : (γ / (1 - γ)) * ((1 - γ) / γ) = 1 := by
    field_simp [ne_of_gt hγ, ne_of_gt (sub_pos.mpr hγ1)]
  rw [hprod, Real.rpow_one]
  rw [Real.rpow_neg hθ.le]
  rfl

/-- A positive real power preserves convergence to zero. -/
theorem positiveRpowTendstoZero
    {ι : Type*} {l : Filter ι} {ratio : ι → ℝ} {p : ℝ}
    (hp : 0 < p) (hratio : Tendsto ratio l (𝓝 0)) :
    Tendsto (fun i => (ratio i) ^ p) l (𝓝 0) :=
  hratio.rpow_const_nhds_zero hp

/-- Filter-level form of Track X localization above the critical scale. -/
theorem supercriticalTranslationTendstoZero
    {ι : Type*} {l : Filter ι} {ε θ : ι → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (hε : ∀ᶠ i in l, 0 < ε i) (hθ : ∀ᶠ i in l, 0 < θ i)
    (hratio : Tendsto
      (fun i => ε i ^ (γ / (1 - γ)) / θ i) l (𝓝 0)) :
    Tendsto (fun i => ε i * θ i ^ (-((1 - γ) / γ))) l (𝓝 0) := by
  have hp : 0 < (1 - γ) / γ := div_pos (sub_pos.mpr hγ1) hγ
  have hpow := positiveRpowTendstoZero hp hratio
  apply hpow.congr'
  filter_upwards [hε, hθ] with i hεi hθi
  exact (supercriticalTranslationIdentity hεi hθi hγ hγ1).symm

/-- The critical fast-time scale vanishes with the small parameter. -/
theorem criticalFastScaleTendstoZero
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => ε i ^ (γ / (1 - γ))) l (𝓝 0) := by
  exact hε.rpow_const_nhds_zero (div_pos hγ (sub_pos.mpr hγ1))

/-- The corresponding physical-time critical scale also vanishes. -/
theorem criticalPhysicalScaleTendstoZero
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {γ : ℝ}
    (_hγ : 0 < γ) (hγ1 : γ < 1)
    (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun i => ε i ^ (1 / (1 - γ))) l (𝓝 0) := by
  exact hε.rpow_const_nhds_zero (div_pos one_pos (sub_pos.mpr hγ1))

end BoltzmannGaussian
