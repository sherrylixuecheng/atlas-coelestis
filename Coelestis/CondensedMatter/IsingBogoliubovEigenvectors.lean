import Coelestis.CondensedMatter.IsingBogoliubovPolynomial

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
  let u := s⁻¹ • (A *ᵥ v)
  have hu : s • u = A *ᵥ v := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hleft : Aᵀ *ᵥ u = s • v := by
    dsimp [u]
    rw [mulVec_smul, mulVec_mulVec, he, smul_smul, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hs, one_mul]
  constructor
  · intro hz
    exact hv (funext fun i => congrFun hz (Sum.inr i))
  · change isingBogoliubovBlock A *ᵥ Sum.elim u v = s • Sum.elim u v
    rw [isingBogoliubovBlock, fromBlocks_mulVec]
    have h₁ : Sum.elim u v ∘ Sum.inl = u := rfl
    have h₂ : Sum.elim u v ∘ Sum.inr = v := rfl
    rw [h₁, h₂, zero_mulVec, zero_mulVec, zero_add, add_zero, hleft, ← hu]
    funext i
    cases i <;> rfl

theorem ising_bogoliubov_signed_modes {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (v : ι → ℝ) (hv : v ≠ 0) (s : ℝ) (hs : 0 < s)
    (he : (Aᵀ * A) *ᵥ v = s ^ 2 • v) :
    ∃ «z₊» «z₋» : ι ⊕ ι → ℝ, «z₊» ≠ 0 ∧ «z₋» ≠ 0 ∧
      isingBogoliubovBlock A *ᵥ «z₊» = s • «z₊» ∧
      isingBogoliubovBlock A *ᵥ «z₋» = (-s) • «z₋» := by
  have hplus := ising_bogoliubov_mode A v hv s hs.ne' he
  have hminus := ising_bogoliubov_mode A v hv (-s) (neg_ne_zero.mpr hs.ne') (by simpa using he)
  exact ⟨_, _, hplus.1, hminus.1, hplus.2, hminus.2⟩

end Coelestis.CondensedMatter