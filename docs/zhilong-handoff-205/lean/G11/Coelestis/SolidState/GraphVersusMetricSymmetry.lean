import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# SS-47 · A symmetry of the bond graph need not be an isometry

Integer matrices act on the vertices `ℤ²`. The square bond set joins points differing by a unit
coordinate vector. Exchanging the axes preserves these bonds. For the rectangular metric
`diag(1, s)` with an integer `s ≥ 2` the exchange is not an isometry, and the integral isometries
are exactly the four diagonal sign matrices. When bonds are defined by the metric, every integral
isometry does preserve them; so the geometric linear symmetries form a subset of the graph ones.

The bridge to `PeriodicGraph.pointStabilizer` in physlib is not included.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open Matrix

/-- Bond displacements of the square graph: `±e₁, ±e₂`. -/
def IsSquareBond (v : Fin 2 → ℤ) : Prop := v 0 ^ 2 + v 1 ^ 2 = 1

/-- The rectangular metric `diag(1, s)`. -/
def rectangularGram (s : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, s]

/-- The exchange of the two axes. -/
def axisExchange : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The exchange preserves the square bonds. -/
theorem axisExchange_preserves_bonds (v : Fin 2 → ℤ) :
    IsSquareBond (axisExchange *ᵥ v) ↔ IsSquareBond v := by
  simp [IsSquareBond, axisExchange, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- The exchange is an isometry of `diag(1, s)` only in the square case. -/
theorem axisExchange_isometry_iff (s : ℤ) :
    axisExchangeᵀ * rectangularGram s * axisExchange = rectangularGram s ↔ s = 1 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simpa [axisExchange, rectangularGram, Matrix.mul_apply, Fin.sum_univ_two] using h00
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisExchange, rectangularGram, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `s ≥ 2` the integral isometries of `diag(1, s)` are the four diagonal sign matrices. -/
theorem rectangular_isometry_iff {s : ℤ} (hs : 2 ≤ s) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Aᵀ * rectangularGram s * A = rectangularGram s ↔
      A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 ^ 2 = 1 ∧ A 1 1 ^ 2 = 1 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h11 := congrFun (congrFun h 1) 1
    simp [rectangularGram, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
    have hLower : A 1 0 = 0 := by
      by_contra hne
      have hSq : 0 < A 1 0 ^ 2 := by positivity
      nlinarith [sq_nonneg (A 0 0)]
    have hFirst : A 0 0 ^ 2 = 1 := by
      rw [hLower] at h00
      linarith [h00, sq (A 0 0)]
    have hne : A 0 0 ≠ 0 := by
      intro hz
      rw [hz] at hFirst
      norm_num at hFirst
    have hUpper : A 0 1 = 0 := by
      rw [hLower] at h01
      have hProd : A 0 0 * A 0 1 = 0 := by linarith
      exact (mul_eq_zero.mp hProd).resolve_left hne
    have hLast : s * A 1 1 ^ 2 = s * 1 := by
      rw [hUpper] at h11
      linarith [h11, mul_assoc (A 1 1) s (A 1 1), mul_comm (A 1 1) s, sq (A 1 1),
        mul_assoc s (A 1 1) (A 1 1)]
    exact ⟨hUpper, hLower, hFirst, mul_left_cancel₀ (by omega) hLast⟩
  · rintro ⟨h01, h10, h00, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rectangularGram, Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
    · linarith [sq (A 0 0)]
    · linear_combination s * h11

/-- If bonds are the nonzero displacements with squared length in a prescribed set, every
invertible integral isometry preserves them. -/
theorem metric_bonds_preserved {ι : Type*} [Fintype ι] {G A : Matrix ι ι ℤ}
    (hIso : Aᵀ * G * A = G) (hInj : ∀ v, A *ᵥ v = 0 → v = 0) (D : Set ℤ) (v : ι → ℤ) :
    (A *ᵥ v ≠ 0 ∧ (A *ᵥ v) ⬝ᵥ (G *ᵥ (A *ᵥ v)) ∈ D) ↔ (v ≠ 0 ∧ v ⬝ᵥ (G *ᵥ v) ∈ D) := by
  have hLength : (A *ᵥ v) ⬝ᵥ (G *ᵥ (A *ᵥ v)) = v ⬝ᵥ (G *ᵥ v) := by
    conv_rhs => rw [← hIso]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v,
      Matrix.vecMul_transpose]
  have hZero : A *ᵥ v = 0 ↔ v = 0 :=
    ⟨hInj v, fun h => by rw [h, Matrix.mulVec_zero]⟩
  rw [hLength, ne_eq, hZero]

end Coelestis.SolidState
