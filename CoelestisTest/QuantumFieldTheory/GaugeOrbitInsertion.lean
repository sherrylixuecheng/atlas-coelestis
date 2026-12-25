import Coelestis.QuantumFieldTheory.GaugeOrbitInsertion

/-! # QF-27 · Faddeev–Popov insertion for `ℤ/2` acting by negation on `Fin 3`

Witness (W): the gauge group `Bool ≅ ℤ/2` with normalized counting law `ν = ½ · count`, acting
on configurations `Fin 3 = ℤ/3` by negation (orbits `{0}` and `{1, 2}`), counting measure `μ`
(negation-invariant). The observable `f = (0, 1, 1)` is gauge invariant and non-constant; the
gauge-fixing weights `w₁ = (1, 2, 0)` and `w₂ = (1, 0, 2)` are not invariant but have orbit
average `1`, and `w = (3, 4, 2)` has orbit average `c = 3`. Both `gauge_orbit_insertion` and
`gauge_slice_independent` are applied.

Known answers (K): `∫ f w₁ dμ = ∫ f w₂ dμ = ∫ f dμ = 2` and `∫ f w dμ = 6 = 3 · 2`, computed
directly as finite sums.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
open MeasureTheory
open scoped ENNReal

private noncomputable def gaugeLaw : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count

private instance : IsProbabilityMeasure gaugeLaw := by
  have hC : Measure.count (Set.univ : Set Bool) = 2 := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card]
    simp
  constructor
  rw [gaugeLaw, Measure.smul_apply, hC, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def flipAct : Bool → Fin 3 ≃ᵐ Fin 3 :=
  fun b => if b then MeasurableEquiv.neg (Fin 3) else MeasurableEquiv.refl (Fin 3)

private def obsF : Fin 3 → ℝ := ![0, 1, 1]
private def wt₁ : Fin 3 → ℝ := ![1, 2, 0]
private def wt₂ : Fin 3 → ℝ := ![1, 0, 2]
private def wt₃ : Fin 3 → ℝ := ![3, 4, 2]

private theorem flip_preserving :
    ∀ g, MeasurePreserving (flipAct g) (Measure.count : Measure (Fin 3)) Measure.count := by
  intro g
  cases g
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg _

private theorem obsF_inv : ∀ g x, obsF (flipAct g x) = obsF x := by
  intro g x
  cases g <;> fin_cases x <;> rfl

private theorem orbit_avg (w : Fin 3 → ℝ) (x : Fin 3) :
    (∫ g, w (flipAct g x) ∂gaugeLaw) = (w x + w (-x)) / 2 := by
  simp [gaugeLaw, integral_smul_measure, flipAct]
  ring

private theorem integrable_any (h : Fin 3 × Bool → ℝ) :
    Integrable h ((Measure.count : Measure (Fin 3)).prod gaugeLaw) :=
  Integrable.of_finite

-- Known answers: the inserted integrals as finite sums.
example : (∫ x, obsF x * wt₁ x ∂Measure.count) = 2 ∧
    (∫ x, obsF x * wt₂ x ∂Measure.count) = 2 ∧ (∫ x, obsF x ∂Measure.count) = 2 ∧
    (∫ x, obsF x * wt₃ x ∂Measure.count) = 6 := by
  simp [obsF, wt₁, wt₂, wt₃, Fin.sum_univ_three]
  norm_num

-- Witness: insertion of a non-invariant weight with orbit average `3`.
example : (∫ x, obsF x * wt₃ x ∂Measure.count) = 3 * ∫ x, obsF x ∂Measure.count :=
  gauge_orbit_insertion gaugeLaw Measure.count flipAct obsF wt₃ 3 flip_preserving obsF_inv
    (Filter.Eventually.of_forall fun x => by
      rw [orbit_avg]; fin_cases x <;> simp [wt₃] <;> norm_num)
    (integrable_any _)

-- Witness: two different normalized gauge choices give the same expectation.
example : (∫ x, obsF x * wt₁ x ∂Measure.count) = ∫ x, obsF x * wt₂ x ∂Measure.count :=
  gauge_slice_independent gaugeLaw Measure.count flipAct obsF wt₁ wt₂ flip_preserving obsF_inv
    (Filter.Eventually.of_forall fun x => by
      rw [orbit_avg]; fin_cases x <;> simp [wt₁])
    (Filter.Eventually.of_forall fun x => by
      rw [orbit_avg]; fin_cases x <;> simp [wt₂])
    (integrable_any _) (integrable_any _)

end Coelestis.QuantumFieldTheory
