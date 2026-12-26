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
  sorry

/-- The exchange is an isometry of `diag(1, s)` only in the square case. -/
theorem axisExchange_isometry_iff (s : ℤ) :
    axisExchangeᵀ * rectangularGram s * axisExchange = rectangularGram s ↔ s = 1 := by
  sorry

/-- For `s ≥ 2` the integral isometries of `diag(1, s)` are the four diagonal sign matrices. -/
theorem rectangular_isometry_iff {s : ℤ} (hs : 2 ≤ s) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    Aᵀ * rectangularGram s * A = rectangularGram s ↔
      A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 ^ 2 = 1 ∧ A 1 1 ^ 2 = 1 := by
  sorry

/-- If bonds are the nonzero displacements with squared length in a prescribed set, every
invertible integral isometry preserves them. -/
theorem metric_bonds_preserved {ι : Type*} [Fintype ι] {G A : Matrix ι ι ℤ}
    (hIso : Aᵀ * G * A = G) (hInj : ∀ v, A *ᵥ v = 0 → v = 0) (D : Set ℤ) (v : ι → ℤ) :
    (A *ᵥ v ≠ 0 ∧ (A *ᵥ v) ⬝ᵥ (G *ᵥ (A *ᵥ v)) ∈ D) ↔ (v ≠ 0 ∧ v ⬝ᵥ (G *ᵥ v) ∈ D) := by
  sorry

end Coelestis.SolidState
