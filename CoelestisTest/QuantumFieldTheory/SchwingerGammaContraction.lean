import Coelestis.QuantumFieldTheory.SchwingerGammaContraction
import Mathlib

/-!
Tests for the four-dimensional Clifford contraction of the QED vertex (QF-03 supplement).

The frame is a real Majorana representation of the Clifford algebra with metric
`η = diag(-1, 1, 1, 1)` (mostly-plus signature), built from the `2 × 2` real matrices
`X = [[0,1],[1,0]]`, `Z = diag(1,-1)` and `J = [[0,1],[-1,0]]`:
`γ₀ = J ⊗ X`, `γ₁ = X ⊗ 1`, `γ₂ = Z ⊗ 1`, `γ₃ = J ⊗ J`, so `γᵢ γⱼ + γⱼ γᵢ = 2 ηᵢⱼ`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory.SchwingerGammaContractionTest

open Coelestis.QuantumFieldTheory

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The frame with integer entries. -/
def γZ : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ := ![
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]]

def ηZ : Fin 4 → ℤ := ![-1, 1, 1, 1]

lemma clifford_int : ∀ i j, γZ i * γZ j + γZ j * γZ i =
    (if i = j then 2 * ηZ i else 0) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

/-- Known answer in integer form: `γ^μ γ₁ γ_μ = -2 γ₁` in four dimensions. -/
lemma contraction_int : ∑ i, ηZ i • (γZ i * γZ 1 * γZ i) = (-2 : ℤ) • γZ 1 := by
  decide

/-- The real frame. -/
def γ (i : Fin 4) : M4 := (Int.castRingHom ℝ).mapMatrix (γZ i)

def η (i : Fin 4) : ℝ := ηZ i

lemma castMatrix_smul (k : ℤ) (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Int.castRingHom ℝ).mapMatrix (k • A) = (k : ℝ) • (Int.castRingHom ℝ).mapMatrix A := by
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    eq_intCast, Int.cast_mul]

lemma castMatrix_one : (Int.castRingHom ℝ).mapMatrix (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 :=
  map_one _

/-- The Clifford relations `γᵢ γⱼ + γⱼ γᵢ = 2 ηᵢⱼ` of the real frame. -/
lemma clifford (i j : Fin 4) :
    γ i * γ j + γ j * γ i = (if i = j then 2 * η i else 0) • (1 : M4) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix (clifford_int i j)
  rw [map_add, map_mul, map_mul, castMatrix_smul, castMatrix_one] at h
  rw [γ, γ, h]
  split_ifs <;> simp [η]

lemma η_sq (i : Fin 4) : η i * η i = 1 := by
  fin_cases i <;> norm_num [η, ηZ]

/-- Anticommutator of a frame vector with a slashed vector `∑ cⱼ γⱼ`. -/
lemma anti (c : Fin 4 → ℝ) (i : Fin 4) :
    γ i * (∑ j, c j • γ j) + (∑ j, c j • γ j) * γ i = (2 * η i * c i) • (1 : M4) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_add, clifford, smul_smul, mul_ite, mul_zero,
    ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  ring

/-- Anticommutator of two slashed vectors. -/
lemma pairing (a b : Fin 4 → ℝ) :
    (∑ j, a j • γ j) * (∑ k, b k • γ k) + (∑ k, b k • γ k) * (∑ j, a j • γ j) =
      (2 * ∑ j, η j * a j * b j) • (1 : M4) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [smul_mul_assoc, mul_smul_comm, ← smul_add, anti, smul_smul]
  rw [← Finset.sum_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The sandwich of the real frame is the cast of the integer sandwich. -/
lemma sandwich_cast (X : Matrix (Fin 4) (Fin 4) ℤ) :
    qedGammaSandwich η γ ((Int.castRingHom ℝ).mapMatrix X) =
      (Int.castRingHom ℝ).mapMatrix (∑ i, ηZ i • (γZ i * X * γZ i)) := by
  rw [qedGammaSandwich, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [castMatrix_smul, map_mul, map_mul]
  rfl

/-- Known answer: the unit contraction `γ^μ γ_μ = 4`. -/
lemma unit_contraction : qedGammaSandwich η γ 1 = (4 : ℝ) • (1 : M4) := by
  have hInt : ∑ i, ηZ i • (γZ i * 1 * γZ i) = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    decide
  rw [← castMatrix_one, sandwich_cast, hInt, castMatrix_smul, castMatrix_one]
  norm_num

/-- Known answer: `γ^μ γ₁ γ_μ = -2 γ₁` in four dimensions. -/
example : qedGammaSandwich η γ (γ 1) = (-2 : ℝ) • γ 1 := by
  rw [γ, sandwich_cast, contraction_int, castMatrix_smul]
  norm_num

/-- External momenta `p = (1,2,0,0)`, `q = (0,1,1,2)` and polarization `g = (1,0,0,1)`. -/
def p : Fin 4 → ℝ := ![1, 2, 0, 0]
def q : Fin 4 → ℝ := ![0, 1, 1, 2]
def g : Fin 4 → ℝ := ![1, 0, 0, 1]

/-- Slashed vectors `P = η_{μν} p^μ γ^ν` and so on. -/
noncomputable def slash (c : Fin 4 → ℝ) : M4 := ∑ i, (η i * c i) • γ i

lemma slash_anti (c : Fin 4 → ℝ) (i : Fin 4) :
    γ i * slash c + slash c * γ i = (2 * c i) • (1 : M4) := by
  rw [slash, anti]
  congr 1
  linear_combination (2 * c i) * η_sq i

/-- Witness: the frame, the three slashed vectors, their Minkowski products and
the integer Clifford data satisfy every hypothesis at once; at `x = 1/3`, `y = 1/4`,
`m = 2` the contraction equals the contracted Schwinger numerator. -/
example :
    qedGammaSandwich η γ
      ((((1 - 1 / 3 : ℝ) • slash p - (1 / 4 : ℝ) • slash q) + (2 : ℝ) • (1 : M4)) * slash g *
        (((1 - 1 / 4 : ℝ) • slash q - (1 / 3 : ℝ) • slash p) + (2 : ℝ) • (1 : M4))) =
      schwingerContractedNumerator (slash p) (slash q) (slash g)
        (∑ j, η j * (η j * g j) * (η j * p j)) (∑ j, η j * (η j * g j) * (η j * q j))
        2 (1 / 3) (1 / 4) :=
  schwinger_raw_gamma_contraction η γ (slash p) (slash q) (slash g) p q g _ _ 2 (1 / 3) (1 / 4)
    unit_contraction (slash_anti p) (slash_anti q) (slash_anti g) rfl rfl rfl
    (pairing _ _) (pairing _ _)

/-- Known answer: the Minkowski products in the witness are `g·p = -1` and `g·q = 2`. -/
example : (∑ j, η j * (η j * g j) * (η j * p j)) = -1 ∧
    (∑ j, η j * (η j * g j) * (η j * q j)) = 2 := by
  norm_num [η, ηZ, g, p, q, Fin.sum_univ_four]

end Coelestis.QuantumFieldTheory.SchwingerGammaContractionTest
