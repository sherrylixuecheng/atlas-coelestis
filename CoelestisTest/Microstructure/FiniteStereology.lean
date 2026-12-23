import Coelestis.Microstructure.FiniteStereology

open scoped BigOperators

namespace Coelestis.Microstructure.Test

example := voxel_stereology (X := Fin 2) (Y := Fin 1) (Z := Fin 1)
  (fun p => decide (p.1 = 0))

open MeasureTheory in
example : (∫ _ω : ℝ, ∫ _x : ℝ, (1:ℝ) ∂Measure.dirac 0 ∂Measure.dirac 0) = 1 := by
  exact stationary_stereology (Measure.dirac (0:ℝ)) (Measure.dirac (0:ℝ))
    (fun _ _ => 1) 1 measurable_const (by simp) (by simp)

/-- A `3 × 2 × 2` checkerboard microstructure (occupied when the index sum is even). -/
private def checker (p : Fin 3 × (Fin 2 × Fin 2)) : Bool :=
  decide ((p.1.val + p.2.1.val + p.2.2.val) % 2 = 0)

/-- The theorem's first identity for the checkerboard: the mean of the section fractions
equals the volume fraction. -/
example :
    (∑ x : Fin 3, (∑ yz : Fin 2 × Fin 2, (if checker (x, yz) then (1 : ℝ) else 0)) /
        (Fintype.card (Fin 2) * Fintype.card (Fin 2))) / Fintype.card (Fin 3) =
      (∑ p : Fin 3 × (Fin 2 × Fin 2), (if checker p then (1 : ℝ) else 0)) /
        (Fintype.card (Fin 3) * Fintype.card (Fin 2) * Fintype.card (Fin 2)) :=
  (voxel_stereology checker).1

/-- Known answer: six of the twelve voxels are occupied, volume fraction `1/2`, and the plane
average of the first section `x = 0` is also `2/4 = 1/2`. -/
example :
    (∑ p : Fin 3 × (Fin 2 × Fin 2), (if checker p then (1 : ℝ) else 0)) / (3 * 2 * 2) = 1 / 2 ∧
      (∑ yz : Fin 2 × Fin 2, (if checker (0, yz) then (1 : ℝ) else 0)) / (2 * 2) = 1 / 2 := by
  have hAll : (Finset.univ.filter fun p : Fin 3 × (Fin 2 × Fin 2) =>
      (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0).card = 6 := by decide
  have hSec : (Finset.univ.filter fun yz : Fin 2 × Fin 2 =>
      (yz.1.val + yz.2.val) % 2 = 0).card = 2 := by decide
  simp only [checker, decide_eq_true_eq, Finset.sum_boole, Fin.val_zero, zero_add]
  rw [hAll, hSec]
  norm_num

open MeasureTheory

/-- Fair coin on `Bool`. -/
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin :=
  ⟨by
    simp only [coin, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul,
      one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- Stationary two-phase layout on `Bool`: phase `occupied ω x = [ω = x]` with fair-coin laws
on both `ω` and `x`. Each site is occupied with probability `p = 1/2`, and the theorem gives
the volume fraction `1/2`. -/
example : (∫ ω, ∫ x, (if ω = x then (1 : ℝ) else 0) ∂coin ∂coin) = 1 / 2 := by
  refine stationary_stereology coin coin (fun ω x => if ω = x then (1 : ℝ) else 0) (1 / 2)
    (measurable_of_finite _) (fun ω x => by by_cases h : ω = x <;> simp [h]) ?_
  intro x
  rw [coin, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac, integral_dirac]
  cases x <;> simp

end Coelestis.Microstructure.Test
