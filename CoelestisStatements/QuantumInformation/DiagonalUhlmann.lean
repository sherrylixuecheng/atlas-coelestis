import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Diagonal Uhlmann overlap (QI-10)

For two density matrices diagonal in the same basis, express purifications as
finite families of ancillary row vectors with diagonal Gram matrices. By
Cauchy–Schwarz the overlap cannot exceed the sum of products of square roots
of corresponding diagonal entries. The aligned square-root purifications
attain the bound, including zero entries.
-/

set_option autoImplicit false

open scoped BigOperators InnerProductSpace

namespace Coelestis.QuantumInformation

/-- The row vectors have the prescribed diagonal reduced density matrix. -/
def HasDiagonalMarginal {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (weight : ι → ℝ) (rows : ι → EuclideanSpace ℂ κ) : Prop :=
  ∀ i j, ⟪rows i, rows j⟫_ℂ = if i = j then (weight i : ℂ) else 0

/-- Any purifications of two diagonal states in a common ancillary space obey the fidelity bound. -/
theorem diagonal_purification_overlap_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] (p q : ι → ℝ)
    (P Q : ι → EuclideanSpace ℂ κ)
    (hP : HasDiagonalMarginal p P) (hQ : HasDiagonalMarginal q Q) :
    ‖∑ i, ⟪P i, Q i⟫_ℂ‖ ≤ ∑ i, Real.sqrt (p i) * Real.sqrt (q i) := by
  sorry

/-- Aligned ancillary basis rows attain the diagonal root fidelity. -/
theorem diagonal_purification_overlap_attained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∃ P Q : ι → EuclideanSpace ℂ ι, HasDiagonalMarginal p P ∧
      HasDiagonalMarginal q Q ∧
      ‖∑ i, ⟪P i, Q i⟫_ℂ‖ = ∑ i, Real.sqrt (p i) * Real.sqrt (q i) := by
  sorry

end Coelestis.QuantumInformation
