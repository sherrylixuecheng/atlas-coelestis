import Coelestis.SoftMatter.OnsagerDiluteGlobalMinimum

/-! PS-43 · Tests for `onsager_dilute_global_minimum`.

Witness: two orientations (`Bool`) with equal probability `1/2`, the ordered
normalized density `f = (3/2, 1/2)`, the alignment kernel `K = +1` on equal and `−1`
on unequal orientations (`B = 1`) and the coupling `C = 1/8`, so `1 − 4CB = 1/2`.
Every hypothesis is discharged. Known answers: the zero-density and isotropic values
of the entropy density. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open MeasureTheory
open scoped ENNReal

/-- The fair two-point probability measure on `Bool`. -/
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

/-- An ordered normalized orientational density. -/
private noncomputable def fOrd (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

/-- Alignment kernel: `+1` for equal orientations, `−1` otherwise. -/
private noncomputable def kAlign (z : Bool × Bool) : ℝ := if z.1 = z.2 then 1 else -1

-- Known answer: `f` has unit mass.
example : ∫ x, fOrd x ∂coin = 1 := by
  rw [integral_coin]
  norm_num [fOrd]

example : (1 - 4 * (1 / 8 : ℝ) * 1) * (∫ x, (fOrd x * Real.log (fOrd x) - fOrd x + 1) ∂coin) ≤
    (∫ x, (fOrd x * Real.log (fOrd x) - fOrd x + 1) ∂coin) +
      (1 / 8) * (∫ z, kAlign z * ((fOrd z.1 - 1) * (fOrd z.2 - 1)) ∂(coin.prod coin)) := by
  refine onsager_dilute_global_minimum coin fOrd kAlign (1 / 8) 1 (by norm_num) zero_le_one
    ?_ Integrable.of_finite ?_ Integrable.of_finite
    (measurable_of_countable kAlign).aestronglyMeasurable ?_
  · intro b
    cases b <;> norm_num [fOrd]
  · rw [integral_coin]
    norm_num [fOrd]
  · intro z
    unfold kAlign
    split_ifs <;> norm_num

-- Known answers: the entropy density vanishes at the isotropic value and at zero density.
example : (Real.sqrt 0 - 1) ^ 2 = 0 * Real.log 0 - 0 + 1 := by norm_num

example {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ _ : X, (1 : ℝ) * Real.log 1 - 1 + 1 ∂μ) = 0 := by simp

end Coelestis.SoftMatter
