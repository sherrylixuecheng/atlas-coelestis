import Coelestis.SoftMatter.OnsagerKernelRangeBound

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory
open scoped ENNReal

private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin := ⟨by
  simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_coin (g : Bool → ℝ) : ∫ x, g x ∂coin = (g true + g false) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul, div_eq_inv_mul]

private noncomputable def orderedDensity (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

private noncomputable def exclusion (z : Bool × Bool) : ℝ := if z.1 = z.2 then 0 else 1

-- The kernel range is [0,1]; coupling 1/3 leaves a positive entropy coefficient.
example :
    (1 - 2 * (1 / 3 : ℝ) * (1 - 0)) *
        (∫ x, (orderedDensity x * Real.log (orderedDensity x) - orderedDensity x + 1) ∂coin) ≤
      (∫ x, (orderedDensity x * Real.log (orderedDensity x) - orderedDensity x + 1) ∂coin) +
        (1 / 3) * ((∫ z, exclusion z * (orderedDensity z.1 * orderedDensity z.2)
          ∂(coin.prod coin)) - 1 / 2) := by
  refine onsager_dilute_pair_energy_range coin orderedDensity exclusion (1 / 3) 0 1 (1 / 2)
    (by norm_num) (by norm_num) ?_ Integrable.of_finite ?_ Integrable.of_finite
    (measurable_of_countable exclusion).aestronglyMeasurable ?_ ?_ ?_
  · intro x
    cases x <;> norm_num [orderedDensity]
  · rw [integral_coin]
    norm_num [orderedDensity]
  · intro z
    unfold exclusion
    split_ifs <;> norm_num
  · intro x y
    cases x <;> cases y <;> simp [exclusion]
  · intro x
    rw [integral_coin]
    cases x <;> norm_num [exclusion]

-- The ordered density has pair energy 3/8, below the isotropic row mean 1/2.
example : (∫ z, exclusion z * (orderedDensity z.1 * orderedDensity z.2) ∂(coin.prod coin)) = 3 / 8 := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_coin]
  norm_num [exclusion, orderedDensity]

end Coelestis.SoftMatter
