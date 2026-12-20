import CoelestisStatements.QuantumFieldTheory.WeinbergWittenRotation
import Mathlib

/-!
# QF-22 · Back-to-back helicity phases and concrete axial tensor weights

The actual axial rotation of the four-vector acts diagonally in the
time, axial and circular polarization basis. Tensor slots multiply the
characters. For opposite momentum directions the equal-helicity state
characters are inverse, and the bra conjugation therefore doubles the
helicity instead of canceling it. Combining these explicit phase
identities with matrix-element covariance gives component vanishing.
The derivation of state characters from full Poincaré representations
and the nonzero charge forward limit remain separate.
-/

set_option autoImplicit false

open Complex Matrix
open scoped ComplexConjugate

namespace Coelestis.QuantumFieldTheory

/-- Axial rotation in time, z, x, y coordinates. -/
noncomputable def axialPhysicalRotation (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, (Real.cos θ : ℂ), -(Real.sin θ : ℂ);
    0, 0, (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- Circular vectors ordered by weights zero, zero, one and minus one. -/
def axialCircularVector (i : Fin 4) : Fin 4 → ℂ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -I], ![0, 0, 1, I]] i

/-- The actual rotation gives the concrete character of each circular vector. -/
theorem axial_physical_rotation_character (θ : ℝ) (i : Fin 4) :
    axialPhysicalRotation θ *ᵥ axialCircularVector i =
      axialRotationPhase (if i = 2 then 1 else if i = 3 then -1 else 0) θ •
        axialCircularVector i := by
  have hNeg : Complex.exp (-(θ : ℂ) * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hNeg' : Complex.exp (-(I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    simpa only [neg_mul, mul_comm (θ : ℂ) I] using hNeg
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [axialPhysicalRotation, axialCircularVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, axialRotationPhase, Pi.smul_apply, smul_eq_mul,
      Complex.exp_ofReal_mul_I, hNeg, hNeg', mul_neg] <;>
    ring_nf <;>
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hNeg'] <;>
    (try ring_nf) <;> simp [Complex.I_sq]

/-- The tensor character is the product of the physically realized slot characters. -/
theorem axial_tensor_character_product {r : ℕ} (a : Fin r → Fin 4) (θ : ℝ) :
    (∏ j, axialRotationPhase (if a j = 2 then 1 else if a j = 3 then -1 else 0) θ) =
      axialRotationPhase (axialTensorWeight a) θ := by
  unfold axialRotationPhase axialTensorWeight
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

 /-- The tensor character is normalized at the identity rotation. -/
theorem axial_tensor_character_at_zero {r : ℕ} (a : Fin r → Fin 4) :
    axialRotationPhase (axialTensorWeight a) 0 = 1 := by
  simp [axialRotationPhase]

/-- Equal-helicity states moving in opposite directions contribute the doubled
helicity character after conjugating the bra phase, with m = 2h. -/
theorem axial_back_to_back_bra_ket_phase (m : ℤ) (θ : ℝ) :
    conj (axialRotationPhase m (-θ / 2)) * axialRotationPhase m (θ / 2) =
      axialRotationPhase m θ := by
  simp only [axialRotationPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    map_intCast, conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Actual state bra/ket phases and the tensor slot transformation law
imply the back-to-back vanishing of any incompatible circular component. -/
theorem weinberg_witten_vanish_of_bra_ket_covariance {r : ℕ} (m : ℤ)
    (A : (Fin r → Fin 4) → ℂ)
    (hCov : ∀ θ a,
      (conj (axialRotationPhase m (-θ / 2)) * axialRotationPhase m (θ / 2)) * A a =
        (∏ j, axialRotationPhase (if a j = 2 then 1 else if a j = 3 then -1 else 0) θ) * A a)
    (a : Fin r → Fin 4) (hMismatch : m ≠ axialTensorWeight a) :
    A a = 0 := by
  apply weinberg_witten_component_zero m A _ a hMismatch
  intro θ a
  simpa only [axial_back_to_back_bra_ket_phase, axial_tensor_character_product] using hCov θ a

end Coelestis.QuantumFieldTheory
