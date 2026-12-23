import Coelestis.MeanField.StabilityHessian

/-!
# Tests for MF-20 (extension of MF-07): Hartree–Fock stability matrices from the energy

1. **The hypotheses can hold together.** For any real symmetric `u`, the tensor
   `⟨pq‖rs⟩ = u_pr u_qs − u_ps u_qr` (the antisymmetrization of `⟨pq|rs⟩ = u_pr u_qs`) satisfies
   `IsRealAntisymERI`. For any tensor, `h = diag ε − G(D₀)` makes the reference canonical. The
   headline theorem is instantiated below with one occupied and one virtual spin orbital and a
   nonzero tensor.
2. **Known answer.** For `ε_i = −1`, `ε_a = 2` and `u = [[1, 1], [1, 3]]` (occupied index first),
   `A = (ε_a − ε_i) + ⟨ai‖ia⟩ = 3 + (1·1 − 3·1) = 1` and `B = ⟨aa‖ii⟩ = 1·1 − 1·1 = 0`, so the
   single entry of `A + B` is `1`.
-/

namespace Coelestis.MeanField.StabilityHessianTest

open Matrix Coelestis.MeanField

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

/-- Non-vacuity: all hypotheses of the headline theorem hold for a nonzero integral tensor. -/
private theorem expansion_witness : ∃ r : ℝ → ℝ, Continuous r ∧ ∀ t : ℝ,
    hfEnergy h₀ (gOf u₀) (rotatedDensity (fun _ : Fin 1 × Fin 1 => (1 : ℝ)) t) =
      hfEnergy h₀ (gOf u₀) refDensity +
        t ^ 2 * secondOrderEnergy (hessianA ε₀ (gOf u₀)) (hessianB (gOf u₀))
          (fun _ => 1) (fun _ => 1) + t ^ 3 * r t :=
  hfEnergy_rotation_expansion h₀ (gOf u₀) ε₀ (gOf_isRealAntisymERI u₀ u₀_symm) h₀_canonical _

/-- Known answer: `A + B = 3 + (1 − 3) + 0 = 1` for the single occupied–virtual pair. -/
private theorem hessian_sum_known :
    (hessianA ε₀ (gOf u₀) + hessianB (gOf u₀)) (0, 0) (0, 0) = 1 := by
  norm_num [hessianA, hessianB, gOf, u₀, ε₀, diagonal_apply]

/-- Known answer for the block `B` alone: `⟨aa‖ii⟩ = 0` for one occupied and one virtual orbital,
since the two direct and exchange products coincide. -/
private theorem hessianB_known : hessianB (gOf u₀) (0, 0) (0, 0) = 0 := by
  simp [hessianB, gOf]

end Coelestis.MeanField.StabilityHessianTest
