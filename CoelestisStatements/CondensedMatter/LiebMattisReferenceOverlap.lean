import Mathlib

/-!
# CD-22 · Extracting ground spin from a Marshall-signed reference state

In a simple ground sector a commuting total-spin-square operator leaves
the ground ray invariant. A reference eigenstate of spin-square with
the Marshall signs has strictly positive overlap with the sector
ground state, so both have the same spin-square eigenvalue. This step
uses the fixed-sector ground-state simplicity proved by the imported
Marshall theorem. Construction of the full bipartite reference
multiplet and the comparison of sector energies remain to be supplied.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.CondensedMatter

theorem lieb_mattis_reference_spin {ι : Type*} [Fintype ι]
    (H Q : Matrix ι ι ℝ) (ε v w : ι → ℝ) (E «λ» : ℝ)
    (hQ : Qᵀ = Q) (hcomm : Commute H Q)
    (hground : H *ᵥ v = E • v)
    (hsimple : ∀ u : ι → ℝ, H *ᵥ u = E • u → ∃ k : ℝ, u = k • v)
    (hRef : Q *ᵥ w = «λ» • w) (hε : ∀ i, ε i ^ 2 = 1)
    (hv : ∀ i, 0 < ε i * v i) (hw : ∀ i, 0 ≤ ε i * w i)
    (hnz : ∃ i, 0 < ε i * w i) :
    Q *ᵥ v = «λ» • v := by
  have hgroundQ : H *ᵥ (Q *ᵥ v) = E • (Q *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hground, Matrix.mulVec_smul]
  obtain ⟨k, hk⟩ := hsimple _ hgroundQ
  obtain ⟨j, hj⟩ := hnz
  have hov : 0 < v ⬝ᵥ w := by
    have ht (i : ι) : (ε i * v i) * (ε i * w i) = v i * w i := by
      calc
        _ = ε i ^ 2 * (v i * w i) := by ring
        _ = _ := by rw [hε, one_mul]
    change 0 < ∑ i, v i * w i
    simp_rw [← ht]
    exact (mul_pos (hv j) hj).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (hv i).le (hw i)) (Finset.mem_univ j))
  have h := Matrix.dotProduct_transpose_mulVec (A := Q) (x := v) (y := w)
  rw [hQ, hk, hRef, dotProduct_smul, dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  rw [dotProduct_comm w v] at h
  have hkl : k = «λ» := by
    apply mul_right_cancel₀ hov.ne'
    exact h.symm
  simpa [hkl] using hk

end Coelestis.CondensedMatter
