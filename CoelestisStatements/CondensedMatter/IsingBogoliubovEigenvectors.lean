import CoelestisStatements.CondensedMatter.IsingBogoliubovPolynomial

/-!
# CD-24 · Positive and negative Bogoliubov modes from Gram eigenvectors

A nonzero eigenvector of the Gram matrix with positive squared
singular value gives eigenvectors of the real Majorana block at both
signed singular values. This is the explicit single-particle mode
construction away from the nullspace. Occupation sectors and the
identification with the Jordan–Wigner Hamiltonian are separate.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

theorem ising_bogoliubov_mode {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hv : v ≠ 0) (s : ℝ) (hs : s ≠ 0)
    (he : (Aᵀ * A) *ᵥ v = s ^ 2 • v) :
    let z := Sum.elim (s⁻¹ • (A *ᵥ v)) v
    z ≠ 0 ∧ isingBogoliubovBlock A *ᵥ z = s • z := by
  sorry

theorem ising_bogoliubov_signed_modes {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hv : v ≠ 0) (s : ℝ) (hs : 0 < s)
    (he : (Aᵀ * A) *ᵥ v = s ^ 2 • v) :
    ∃ «z₊» «z₋» : ι ⊕ ι → ℝ, «z₊» ≠ 0 ∧ «z₋» ≠ 0 ∧
      isingBogoliubovBlock A *ᵥ «z₊» = s • «z₊» ∧
      isingBogoliubovBlock A *ᵥ «z₋» = (-s) • «z₋» := by
  sorry

end Coelestis.CondensedMatter
