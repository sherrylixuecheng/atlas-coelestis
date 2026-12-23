import Coelestis.SoftMatter.OnsagerPairCentering

/-!
# PS-69 · Tests for `onsager_pair_energy_centered`

Witness: two orientations (`Bool`) with probability `1/2` each, the symmetric alignment
kernel `K = +1` on equal and `−1` on unequal orientations (row average `m = 0`, bound
`B = 1`) and the ordered density `f = (3/2, 1/2)`. Every hypothesis is discharged.
Known answer: the pair energy of `f` is `1/4`; the constant-kernel Dirac case gives `4`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Coelestis.SoftMatter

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

private noncomputable def fOrd (b : Bool) : ℝ := if b then 3 / 2 else 1 / 2

private noncomputable def kAlign (z : Bool × Bool) : ℝ := if z.1 = z.2 then 1 else -1

example : (∫ z, kAlign z * (fOrd z.1 * fOrd z.2) ∂(coin.prod coin)) - 0 =
    ∫ z, (kAlign z - 0) * ((fOrd z.1 - 1) * (fOrd z.2 - 1)) ∂(coin.prod coin) := by
  refine onsager_pair_energy_centered coin kAlign fOrd 0 1
    (measurable_of_countable kAlign).aestronglyMeasurable ?_ ?_ ?_ Integrable.of_finite ?_
  · intro z
    unfold kAlign
    split_ifs <;> norm_num
  · intro x y
    cases x <;> cases y <;> simp [kAlign]
  · intro x
    rw [integral_coin]
    cases x <;> norm_num [kAlign]
  · rw [integral_coin]
    norm_num [fOrd]

-- Known answer: `E[K f f] = ((3/2)² + (1/2)² − 2 · 3/4) / 4 = 1/4`.
example : (∫ z, kAlign z * (fOrd z.1 * fOrd z.2) ∂(coin.prod coin)) = 1 / 4 := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_coin]
  norm_num [kAlign, fOrd]

example : (∫ _z : Unit × Unit, (4 : ℝ) ∂((Measure.dirac ()).prod (Measure.dirac ()))) =
    4 := by
  simp

end Coelestis.SoftMatter
