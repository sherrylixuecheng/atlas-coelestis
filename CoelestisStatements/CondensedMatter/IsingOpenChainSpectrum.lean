import CoelestisStatements.CondensedMatter.IsingMajoranaFactorization
import ToMathlib.Analysis.InnerProductSpace.SingularValues

/-!
# CD-23 · Open-chain Ising energies from a real singular value decomposition

AxQMLib's singular vectors provide the right basis and the left orthonormal
frame on the support of the singular values. Mathlib extends the left
frame to a basis, so the decomposition includes zero frequencies.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators InnerProductSpace

namespace Coelestis.CondensedMatter

/-- Real entrywise singular-value factorization, including rank-deficient matrices. -/
theorem ising_real_coefficient_factorization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let σ := fun j : Fin n => A.toEuclideanLin.singularValues j.val
    ∃ U V : Matrix (Fin n) (Fin n) ℝ,
      (∀ j k, ∑ i, U i j * U i k = if j = k then 1 else 0) ∧
      (∀ j k, ∑ i, V i j * V i k = if j = k then 1 else 0) ∧
      ∀ i k, A i k = ∑ j, σ j * (U i j * V k j) := by
  sorry

/-- The real coefficients of the ordered left/right Majorana products. -/
noncomputable def isingOpenChainCoefficients {n : ℕ} (h : Fin n → ℝ)
    (J : Fin (n - 1) → ℝ) (left right : Fin (n - 1) → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => (if i = k then -h i else 0) +
    ∑ b, if i = right b ∧ k = left b then J b else 0

/-- The exact spectrum and characteristic polynomial of the finite open chain. -/
theorem ising_open_chain_spectrum {n : ℕ} (h : Fin n → ℝ) (J : Fin (n - 1) → ℝ)
    (left right : Fin (n - 1) → Fin n) (hNext : ∀ b, (right b).val = (left b).val + 1)
    (E : ℂ) :
    let A := isingOpenChainCoefficients h J left right
    let ω := fun j : Fin n => (A.toEuclideanLin.singularValues j.val : ℂ)
    let H := (∑ i, (h i : ℂ) • Fermionic.pauliZ i) +
      (∑ b, (J b : ℂ) • (Fermionic.pauliX (left b) * Fermionic.pauliX (right b)))
    ((∃ x : Fermionic.FockIndex n → ℂ, x ≠ 0 ∧ H *ᵥ x = E • x) ↔
      ∃ s : Fin n → ℂ, (∀ j, s j = 1 ∨ s j = -1) ∧ E = ∑ j, ω j * s j) ∧
    H.charpoly = ∏ a : Fin n → Fin 2, (Polynomial.X -
      Polynomial.C (∑ j, ω j * isingModeSign (a j))) := by
  sorry

end Coelestis.CondensedMatter
