import Coelestis.QuantumFieldTheory.FiniteMassSpectralMeasure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

private def testMassSq : Fin 4 → ℝ≥0 :=
  fun i => if i.val < 2 then 1 else 3

private noncomputable def testOverlap : Fin 4 → ℂ := fun _ => 1 / 2

private theorem testOverlap_norm (i : Fin 4) : ‖testOverlap i‖ = 1 / 2 := by
  norm_num [testOverlap, norm_div]

private theorem testOverlap_normalized : ∑ i, ‖testOverlap i‖ ^ 2 = 1 := by
  norm_num [Fin.sum_univ_four, testOverlap_norm]

-- Two different channels at the same mass contribute to the same atom.
example : finiteMassSpectralMeasure testMassSq testOverlap {1} = (1 / 2 : ℝ≥0∞) := by
  rw [(finite_mass_spectral_normalized_atom testMassSq testOverlap
    testOverlap_normalized 1).2.1, Finset.sum_filter]
  norm_num [Fin.sum_univ_four, testMassSq, testOverlap_norm]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

-- At Euclidean momentum squared one, the kernel weights are 1/2 and 1/4.
example : (∫ s, (1 + (s : ℝ))⁻¹ ∂finiteMassSpectralMeasure testMassSq testOverlap) = 3 / 8 := by
  rw [finite_mass_spectral_integral]
  norm_num [Fin.sum_univ_four, testMassSq, testOverlap_norm]

end Coelestis.QuantumFieldTheory
