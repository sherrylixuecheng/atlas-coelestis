import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.NoncommRing

/-!
# CR-10 · Truncated coupled-cluster equations are size-consistent for two fragments

For noninteracting fragments with Hamiltonian `H_A ⊗ 1 + 1 ⊗ H_B` and cluster operator
`T_A ⊗ 1 + 1 ⊗ T_B`, the similarity-transformed Hamiltonian is again a Kronecker sum. Its column at
the product reference is supported on configurations with at least one fragment in its reference.
Consequently, if each fragment satisfies its own projected amplitude equations on some set of
excited configurations, the composite satisfies them on every product configuration built from
those sets and the references, with energy `E_A + E_B`. No exactness of the truncated solution is
assumed. The conclusion is about the product amplitudes; the projected equations can have other
roots.

Proof idea: the exponential of a Kronecker sum is the Kronecker product of the exponentials, and
the off-diagonal column entries are read off from the identity matrices.

Not covered: extensivity for interacting systems and the linked-cluster theorem.
Catalogue id CR-10.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix FQChem.VariationalMethods NormedSpace
open scoped Kronecker

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Operator of two noninteracting fragments. -/
def kroneckerSum (A : Matrix m m ℂ) (B : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  A ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ B

/-- The coupled-cluster similarity transform of a Kronecker sum is the Kronecker sum of the
transforms. -/
theorem transformed_kroneckerSum (HA TA : Matrix m m ℂ) (HB TB : Matrix n n ℂ) :
    transformed (kroneckerSum HA HB) (kroneckerSum TA TB) =
      kroneckerSum (transformed HA TA) (transformed HB TB) := by
  have hneg : -kroneckerSum TA TB = kroneckerSum (-TA) (-TB) := by
    ext p q
    simp only [kroneckerSum, Matrix.neg_apply, Matrix.add_apply, kronecker_apply]
    ring
  have hexp : ∀ (A : Matrix m m ℂ) (B : Matrix n n ℂ),
      exp (kroneckerSum A B) = exp A ⊗ₖ exp B :=
    fun A B => Matrix.exp_kronecker_one_add_one_kronecker A B
  rw [transformed, hneg, hexp, hexp]
  simp only [kroneckerSum, mul_add, add_mul, ← mul_kronecker_mul, mul_one, transformed,
    expClusterInverse]

/-- The column of a Kronecker sum at a product reference. -/
theorem kroneckerSum_reference_column (A : Matrix m m ℂ) (B : Matrix n n ℂ)
    (a a₀ : m) (b b₀ : n) :
    kroneckerSum A B (a, b) (a₀, b₀) =
      A a a₀ * (if b = b₀ then 1 else 0) + (if a = a₀ then 1 else 0) * B b b₀ := by
  simp only [kroneckerSum, Matrix.add_apply, kronecker_apply, Matrix.one_apply]

/-- Fragment solutions of truncated projected equations give a composite solution on all
products of allowed configurations, with additive energy. -/
theorem truncated_cc_size_consistent (HA TA : Matrix m m ℂ) (HB TB : Matrix n n ℂ)
    (a₀ : m) (b₀ : n) (SA : Set m) (SB : Set n)
    (hA : ∀ a ∈ SA, transformed HA TA a a₀ = 0) (hB : ∀ b ∈ SB, transformed HB TB b b₀ = 0) :
    (∀ a b, (a = a₀ ∨ a ∈ SA) → (b = b₀ ∨ b ∈ SB) → (a ≠ a₀ ∨ b ≠ b₀) →
      transformed (kroneckerSum HA HB) (kroneckerSum TA TB) (a, b) (a₀, b₀) = 0) ∧
    transformed (kroneckerSum HA HB) (kroneckerSum TA TB) (a₀, b₀) (a₀, b₀) =
      transformed HA TA a₀ a₀ + transformed HB TB b₀ b₀ := by
  rw [transformed_kroneckerSum]
  constructor
  · intro a b ha hb hne
    rw [kroneckerSum_reference_column]
    by_cases hae : a = a₀
    · have hbe : b ≠ b₀ := hne.resolve_left (not_not_intro hae)
      simp [hbe, hB b (hb.resolve_left hbe)]
    · by_cases hbe : b = b₀
      · simp [hae, hA a (ha.resolve_left hae)]
      · simp [hae, hbe]
  · rw [kroneckerSum_reference_column]
    simp

end Coelestis.Correlation
