import Coelestis.SolidState.CyclicPointGroupExtensions

/-!
# Tests for SS-03 · cyclic point-group extensions

Witnesses that the hypotheses hold together, and known answers:

* `-1` and the rotoinversion `-4` are fixed-point-free; the lift `y ↦ -y + t` has the fixed
  origin `t / 2`.
* `P2` (twofold axis along `b`, primitive lattice): all entries of `1 + A` are even, and the
  half axial translation `(0, 1/2, 0)` is the non-split `2₁` screw.
* `C2` (centred lattice, primitive basis `(a+b)/2, (-a+b)/2, c`): `1 + A` has an odd entry, and
  the compatible lift with shift `(1/2, 1/2, 0)` splits.
-/

set_option autoImplicit false

open Matrix

namespace Coelestis.SolidState.Test

/-- Inversion `-1`. -/
def inversion3 : Matrix (Fin 3) (Fin 3) ℚ := -1

/-- Rotoinversion `-4` about the `c` axis. -/
def rotoinversion4 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; -1, 0, 0; 0, 0, -1]

/-- Twofold rotation about `b`, primitive lattice (`P2`). -/
def twofoldP : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Twofold rotation about `b` in a primitive basis of the `C`-centred lattice (`C2`). -/
def twofoldC : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 0; 0, 0, -1]

theorem inversion3_sq : inversion3 ^ 2 = 1 := by simp [inversion3, sq]

theorem inversion3_free : (1 - inversion3).det ≠ 0 := by
  have h : (1 : Matrix (Fin 3) (Fin 3) ℚ) - inversion3 = (2 : ℚ) • 1 := by
    ext i j
    simp only [inversion3, sub_neg_eq_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h, Matrix.det_smul, Matrix.det_one]
  norm_num

/-- Known answer: the inversion lift `y ↦ -y + t` fixes `t / 2` and squares to the identity. -/
example (t : Fin 3 → ℚ) : inversion3 *ᵥ ((1 / 2 : ℚ) • t) + t = (1 / 2 : ℚ) • t := by
  funext i
  simp [inversion3, Matrix.neg_mulVec]
  ring

example (t x : Fin 3 → ℚ) : (fun y => inversion3 *ᵥ y + t)^[2] x = x :=
  fixedFree_affine_lift_pow inversion3 2 inversion3_sq inversion3_free t x

theorem rotoinversion4_pow : rotoinversion4 ^ 4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotoinversion4, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

theorem rotoinversion4_free : (1 - rotoinversion4).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp [rotoinversion4]
  norm_num

example (t x : Fin 3 → ℚ) : (fun y => rotoinversion4 *ᵥ y + t)^[4] x = x :=
  fixedFree_affine_lift_pow rotoinversion4 4 rotoinversion4_pow rotoinversion4_free t x

theorem twofoldP_sq : twofoldP * twofoldP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twofoldP, Matrix.mul_apply, Fin.sum_univ_three]

theorem twofoldP_det : twofoldP.det = 1 := by
  simp [twofoldP, Matrix.det_fin_three]

theorem twofoldP_ne : twofoldP ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [twofoldP] at this

/-- Known answer: every entry of `1 + A` is even for the primitive lattice. -/
theorem twofoldP_even : ∀ i j, Even ((1 + twofoldP) i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twofoldP]

/-- Known answer: the `2₁` screw `(0, 1/2, 0)` is compatible and does not split. -/
example : ¬ latticeInvolutiveLift twofoldP ![0, 1 / 2, 0] := by
  have hCompat : (![0, 1 / 2, 0] : Fin 3 → ℚ) + twofoldP.map (Int.castRingHom ℚ) *ᵥ ![0, 1 / 2, 0] =
      fun i => ((![0, 1, 0] : Fin 3 → ℤ) i : ℚ) := by
    funext i
    fin_cases i <;> norm_num [twofoldP, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [involution_lift_splits_iff twofoldP twofoldP_sq _ _ hCompat]
  rintro ⟨w, hw⟩
  have h1 := congrFun hw 1
  simp [twofoldP, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at h1
  omega

example := (twofold_rotation_lift_classes twofoldP twofoldP_sq twofoldP_det twofoldP_ne).2
  twofoldP_even

theorem twofoldC_sq : twofoldC * twofoldC = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twofoldC, Matrix.mul_apply, Fin.sum_univ_three]

theorem twofoldC_det : twofoldC.det = 1 := by
  simp [twofoldC, Matrix.det_fin_three]

theorem twofoldC_ne : twofoldC ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [twofoldC] at this

/-- Known answer: `1 + A` has the odd entry `1` for the centred lattice. -/
theorem twofoldC_odd : ∃ i j, Odd ((1 + twofoldC) i j) :=
  ⟨0, 1, by simp [twofoldC]⟩

/-- The compatible lift with shift `(1/2, 1/2, 0)` splits in `C2`. -/
example : latticeInvolutiveLift twofoldC ![1 / 2, 1 / 2, 0] := by
  refine (twofold_rotation_lift_classes twofoldC twofoldC_sq twofoldC_det twofoldC_ne).1
    twofoldC_odd _ ⟨![1, 1, 0], ?_⟩
  funext i
  fin_cases i <;> simp [twofoldC, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

end Coelestis.SolidState.Test
