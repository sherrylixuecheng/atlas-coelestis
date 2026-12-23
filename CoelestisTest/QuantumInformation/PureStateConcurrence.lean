import Coelestis.QuantumInformation.PureStateConcurrence

/-!
# Tests for the QI-28 supplement · Concurrence of a pure two-qubit state

1. **The hypotheses can hold together**: the theorems have no hypotheses; the product state
   `|0⟩ ⊗ (|0⟩ + |1⟩)` is a witness of `IsProductState`, so the iff is not vacuous on either side.
2. **Known answers**: the Bell state `(|00⟩ + |11⟩)/√2` has `C = 1`, and so has Wootters'
   spectral concurrence of its density matrix; the product state above has `C = 0`; the Bell
   state is not a product state.
-/

namespace Coelestis.QuantumInformation.ConcurrenceTest

open Coelestis.QuantumInformation

/-- The Bell state `(|00⟩ + |11⟩)/√2`. -/
private noncomputable def bell : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then ((√2)⁻¹ : ℝ) else 0

/-- The product state `|0⟩ ⊗ (|0⟩ + |1⟩)`. -/
private def prod0plus : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = 0 then 1 else 0

private theorem bell_concurrence : pureConcurrence bell = 1 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hD : bell (0, 0) * bell (1, 1) - bell (0, 1) * bell (1, 0) = ((1 / 2 : ℝ) : ℂ) := by
    simp only [bell]
    norm_num
    rw [← mul_inv, ← sq]
    have : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast h2
    rw [this]; norm_num
  rw [pureConcurrence, hD, Complex.norm_real, Real.norm_eq_abs]; norm_num

/-- Known answer: Wootters' spectral formula gives `C(|Φ⁺⟩⟨Φ⁺|) = 1`. -/
example : ckwWoottersConcurrence (pureDensity bell) = 1 := by
  rw [woottersConcurrence_pureDensity, bell_concurrence]

/-- Known answer: the spin-flip overlap of the Bell state has modulus one. -/
example : ‖∑ i, ∑ j, bell i * ckwSpinFlipOp i j * bell j‖ = 1 := by
  rw [← pureConcurrence_eq_spinFlip, bell_concurrence]

/-- Non-vacuity: `|0⟩ ⊗ (|0⟩ + |1⟩)` is a product state. -/
private theorem prod_isProduct : IsProductState prod0plus :=
  ⟨![1, 0], ![1, 1], fun i j => by fin_cases i <;> fin_cases j <;> simp [prod0plus]⟩

/-- Known answer: its concurrence is zero. -/
example : pureConcurrence prod0plus = 0 :=
  (pureConcurrence_eq_zero_iff _).2 prod_isProduct

/-- The Bell state is entangled. -/
example : ¬ IsProductState bell := by
  rw [← pureConcurrence_eq_zero_iff, bell_concurrence]; norm_num

end Coelestis.QuantumInformation.ConcurrenceTest
