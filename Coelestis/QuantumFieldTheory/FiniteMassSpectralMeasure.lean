import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite mass-squared spectral measure (QF-127)

A finite set of orthonormal channel coordinates has specified nonnegative mass
squares and complex overlaps with a state. The diagonal quadratic form of any
real mass-squared kernel is its integral against the positive atomic measure
weighted by the squared overlap moduli. Repeated masses contribute to a single
atom. With an explicitly normalized state, each atom has weight at most one.

The choice `s ↦ (q + s)⁻¹` with `q > 0` gives the Euclidean scalar propagator
kernel. The finite model assumes the mass labels and diagonal action. It leaves
the positive tempered measure and mass-shell disintegration of the connected
Wightman two-point distribution to QF-20.
-/

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- The positive measure of the mass-squared labels weighted by overlap moduli. -/
noncomputable def finiteMassSpectralMeasure {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) : Measure ℝ≥0 :=
  ∑ i, ENNReal.ofReal (‖overlap i‖ ^ 2) • Measure.dirac (massSq i)

/-- In orthonormal channel coordinates the spectral integral is the diagonal
quadratic form for every real scalar kernel of the mass square. -/
theorem finite_mass_spectral_integral {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ) (kernel : ℝ≥0 → ℝ) :
    (∫ s, kernel s ∂finiteMassSpectralMeasure massSq overlap) =
      ∑ i, ‖overlap i‖ ^ 2 * kernel (massSq i) := by
  rw [finiteMassSpectralMeasure, integral_finsetSum_measure]
  · simp [integral_smul_measure, integral_dirac]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- All channels with the same mass square contribute to its atom. For a
normalized overlap vector the measure has unit mass, bounding each atom. -/
theorem finite_mass_spectral_normalized_atom {ι : Type*} [Fintype ι]
    (massSq : ι → ℝ≥0) (overlap : ι → ℂ)
    (normalized : ∑ i, ‖overlap i‖ ^ 2 = 1) (s : ℝ≥0) :
    finiteMassSpectralMeasure massSq overlap Set.univ = 1 ∧
    finiteMassSpectralMeasure massSq overlap {s} =
      ∑ i with massSq i = s, ENNReal.ofReal (‖overlap i‖ ^ 2) ∧
    finiteMassSpectralMeasure massSq overlap {s} ≤ 1 := by
  classical
  have hTotal : finiteMassSpectralMeasure massSq overlap Set.univ = 1 := by
    simp only [finiteMassSpectralMeasure, _root_.sum_apply,
      smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖overlap i‖), normalized]
    simp
  refine ⟨hTotal, ?_, hTotal ▸ measure_mono (Set.subset_univ {s})⟩
  rw [finiteMassSpectralMeasure, _root_.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : massSq i = s <;>
    simp [h, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton s)]

end Coelestis.QuantumFieldTheory
