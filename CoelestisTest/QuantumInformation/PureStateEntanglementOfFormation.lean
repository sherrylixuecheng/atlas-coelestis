import Coelestis.QuantumInformation.PureStateEntanglementOfFormation

/-!
# Tests for QI-138 · Pure-state entanglement as a function of concurrence

1. **The hypotheses can hold together**: the product state `|00⟩` is normalized, so the
   normalization hypothesis `hNorm` is satisfiable.
2. **Known answers**: `E(0) = 0` and `E(1) = log 2` for the closed-form function; the product
   state `|00⟩` has concurrence `0` and hence zero entropy of entanglement.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.EntanglementOfFormationTest

open Coelestis.QuantumInformation

/-- The product state `|00⟩`. -/
private def ket00 : Fin 2 × Fin 2 → ℂ := fun ab => if ab = (0, 0) then 1 else 0

/-- Witness: `|00⟩` satisfies the normalization hypothesis. -/
private theorem ket00_norm : ∑ ab, ‖ket00 ab‖ ^ 2 = 1 := by
  simp [ket00, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem ket00_concurrence : pureConcurrence ket00 = 0 := by
  simp [pureConcurrence, ket00]

/-- Known answer: a product state (`C = 0`) has `E = 0`. -/
private theorem pureEntanglementOfFormation_zero : pureEntanglementOfFormation 0 = 0 := by
  rw [pureEntanglementOfFormation,
    show (1 + Real.sqrt (1 - (0 : ℝ) ^ 2)) / 2 = 1 by norm_num, Real.binEntropy_one]

/-- Known answer: a maximally entangled state (`C = 1`) has `E = log 2`. -/
private theorem pureEntanglementOfFormation_one : pureEntanglementOfFormation 1 = Real.log 2 := by
  rw [pureEntanglementOfFormation,
    show (1 + Real.sqrt (1 - (1 : ℝ) ^ 2)) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

/-- The entropy of entanglement of `|00⟩` is zero. -/
example : spectralVonNeumannEntropy (pureReducedA_isHermitian ket00) = 0 := by
  rw [pureReducedA_entropy ket00 ket00_norm, ket00_concurrence, pureEntanglementOfFormation_zero]

/-- The concurrence of `|00⟩` lies in `[0, 1]`, as the general bound says. -/
example : pureConcurrence ket00 ∈ Set.Icc (0 : ℝ) 1 :=
  pureConcurrence_mem_Icc ket00 ket00_norm

end Coelestis.QuantumInformation.EntanglementOfFormationTest
