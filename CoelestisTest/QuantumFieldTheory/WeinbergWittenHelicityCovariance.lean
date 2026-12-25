import Coelestis.QuantumFieldTheory.WeinbergWittenHelicityCovariance

/-! Tests for `WeinbergWittenHelicityCovariance` (QF-22).

Known answers: the positive circular vector has rotation character `e^{iθ}`; the rank-two tensor
slots `(+, +)` carry weight `2` and `(+, -)` weight `0`; the unit-weight phase at `θ = π` is `-1`.
Witness: for back-to-back helicity-one states (`m = 2h = 2`) the rank-two amplitude
`A = 5` on the slot `(+, +)` and `0` elsewhere is nonzero and satisfies the bra/ket covariance
law for every rotation angle and every component; the theorem then forces the mismatched
component `(+, -)` to vanish. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex Matrix
open scoped ComplexConjugate

example (θ : ℝ) : axialPhysicalRotation θ *ᵥ axialCircularVector 2 =
    axialRotationPhase 1 θ • axialCircularVector 2 := by
  simpa using axial_physical_rotation_character θ 2

/-- Known answer: the unit-weight phase at a half turn is `-1`. -/
example : axialRotationPhase 1 Real.pi = -1 := by
  simp [axialRotationPhase, Complex.exp_pi_mul_I]

private lemma weight_pp : axialTensorWeight (![2, 2] : Fin 2 → Fin 4) = 2 := by decide

/-- Known answer: a mixed-helicity rank-two slot has weight `0`. -/
example : axialTensorWeight (![2, 3] : Fin 2 → Fin 4) = 0 := by decide

/-- A nonzero rank-two amplitude supported on the `(+, +)` slot. -/
private noncomputable def wwA : (Fin 2 → Fin 4) → ℂ :=
  fun a => if a = ![2, 2] then 5 else 0

private lemma wwA_cov : ∀ θ a,
    (conj (axialRotationPhase 2 (-θ / 2)) * axialRotationPhase 2 (θ / 2)) * wwA a =
      (∏ j, axialRotationPhase (if a j = 2 then 1 else if a j = 3 then -1 else 0) θ) * wwA a := by
  intro θ a
  by_cases ha : a = ![2, 2]
  · subst ha
    rw [axial_back_to_back_bra_ket_phase, axial_tensor_character_product, weight_pp]
  · simp [wwA, ha]

/-- Witness: the nonzero amplitude satisfies all hypotheses, so the mismatched component vanishes. -/
example : wwA ![2, 2] = 5 ∧ wwA ![2, 3] = 0 :=
  ⟨by simp [wwA],
    weinberg_witten_vanish_of_bra_ket_covariance 2 wwA wwA_cov ![2, 3] (by decide)⟩

end Coelestis.QuantumFieldTheory
