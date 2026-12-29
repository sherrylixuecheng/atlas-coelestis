import Coelestis.MeanField.StabilityHessianExp

/-!
# Tests for MF-20 (exact rotation `exp(tK)`): Hartree–Fock stability matrices along `exp(tK)`

1. **The hypotheses can hold together.** The same one-occupied, one-virtual example as the tests of
   `StabilityHessian`: `⟨pq‖rs⟩ = u_pr u_qs − u_ps u_qr` with `u = [[1, 1], [1, 3]]` (a nonzero tensor
   with the symmetries `IsRealAntisymERI`), `ε_i = −1`, `ε_a = 2`, and `h = diag ε − G(D₀)`, which
   makes the reference canonical. The headline theorem is instantiated for `κ = 1`.
2. **Known answers.** At `t = 0` the exact rotation is the identity, so `exp(0·K) D₀ exp(0·K)ᵀ = D₀`
   for every `κ`. (For the example, `A + B = 1` is checked in the tests of `StabilityHessian`.)
-/

set_option autoImplicit false

namespace Coelestis.MeanField.StabilityHessianExpTest

open Matrix Coelestis.MeanField Asymptotics Filter Topology

/-- Antisymmetrized integrals built from a real matrix `u`: `⟨pq‖rs⟩ = u_pr u_qs − u_ps u_qr`. -/
private def gOf {n : Type*} (u : Matrix n n ℝ) : n → n → n → n → ℝ :=
  fun p q r s => u p r * u q s - u p s * u q r

/-- For symmetric `u` these integrals have the symmetries of real antisymmetrized integrals. -/
private theorem gOf_isRealAntisymERI {n : Type*} (u : Matrix n n ℝ) (hSymm : ∀ p q, u p q = u q p) :
    IsRealAntisymERI (gOf u) where
  antisymm p q r s := by
    simp only [gOf]
    ring
  herm p q r s := by
    simp only [gOf]
    rw [hSymm r p, hSymm s q, hSymm r q, hSymm s p]
    ring

/-- For every integral tensor, `h = diag ε − G(D₀)` makes the reference determinant canonical. -/
private theorem fockMatrix_canonical {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ) (p q : o ⊕ v) :
    fockMatrix (diagonal ε - Matrix.of fun p r => ∑ q, ∑ s, g p q r s * refDensity q s) g p q =
      if p = q then ε p else 0 := by
  rw [fockMatrix, sub_add_cancel, diagonal_apply]

/-- Orbital energies: `ε_i = −1` (occupied), `ε_a = 2` (virtual). -/
private def ε₀ : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => -1) (fun _ => 2)

/-- `u = [[1, 1], [1, 3]]` in the occupied–virtual block form. -/
private def u₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks !![1] !![1] !![1] !![3]

private theorem u₀_symm : ∀ p q, u₀ p q = u₀ q p := by
  intro p q
  rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;> rfl

/-- The one-electron matrix making the reference canonical. -/
private noncomputable def h₀ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  diagonal ε₀ - Matrix.of fun p r => ∑ q, ∑ s, gOf u₀ p q r s * refDensity q s

private theorem h₀_canonical : ∀ p q, fockMatrix h₀ (gOf u₀) p q = if p = q then ε₀ p else 0 :=
  fockMatrix_canonical (gOf u₀) ε₀

/-- Known answer: at `t = 0` the exactly rotated density is the reference density `D₀`. -/
theorem expRotatedDensity_zero {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o]
    [DecidableEq v] (κ : o × v → ℝ) : expRotatedDensity κ 0 = refDensity := by
  simp [expRotatedDensity, NormedSpace.exp_zero]

/-- Non-vacuity: all hypotheses of the headline theorem hold for a nonzero integral tensor, and the
energy along `exp(tK)` matches `E₀ + t² κᵀ(A + B)κ` to `O(t³)`. -/
theorem expansion_witness :
    (fun t : ℝ => hfEnergy h₀ (gOf u₀) (expRotatedDensity (fun _ : Fin 1 × Fin 1 => (1 : ℝ)) t) -
        hfEnergy h₀ (gOf u₀) refDensity -
        t ^ 2 * secondOrderEnergy (hessianA ε₀ (gOf u₀)) (hessianB (gOf u₀))
          (fun _ => 1) (fun _ => 1)) =O[𝓝 0] fun t => t ^ 3 :=
  hfEnergy_expRotation_expansion h₀ (gOf u₀) ε₀ (gOf_isRealAntisymERI u₀ u₀_symm) h₀_canonical _

end Coelestis.MeanField.StabilityHessianExpTest
