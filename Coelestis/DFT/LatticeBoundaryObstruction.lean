import QM.Finite.GroundState
import Mathlib.Tactic.NormNum

/-!
# DF-29 · Hopping obstruction to a fully localized lattice ground density

If the normalized one-particle density is concentrated on a single site,
the state vector vanishes at every other site. A hopping entry from
the occupied site to a different site then prevents the vector being
an eigenvector. In a real symmetric one-particle Hamiltonian this
excludes the proposed boundary density from the pure-state
ground-state representation.
-/
namespace Coelestis.DFT

open QM.Finite Matrix

/-- A nonzero hopping from a site prevents a ground-state density concentrated
entirely on that site, even with arbitrary diagonal potentials. -/
theorem hopping_excludes_localized_ground {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsSymm) {i j : ι} (hij : j ≠ i) (hHop : H j i ≠ 0)
    {ψ : ι → ℝ} (hSite : ψ i ^ 2 = 1) (hOther : ∀ k, k ≠ i → ψ k ^ 2 = 0) :
    ¬ IsGroundState H ψ := by
  intro hGround
  have hVan (k : ι) (hk : k ≠ i) : ψ k = 0 := by
    have hs := hOther k hk
    rwa [pow_eq_zero_iff (by decide : 2 ≠ 0)] at hs
  have hi : ψ i ≠ 0 := by
    intro h
    simp [h] at hSite
  have hEig := congrFun (isGroundState_eigen hH hGround) j
  rw [Pi.smul_apply, smul_eq_mul, hVan j hij, mul_zero] at hEig
  have hRow : (H *ᵥ ψ) j = H j i * ψ i := by
    unfold mulVec dotProduct
    exact Finset.sum_eq_single i (fun k _ hi' ↦ by rw [hVan k hi', mul_zero])
      (fun hi' ↦ (hi' (Finset.mem_univ i)).elim)
  rw [hRow] at hEig
  exact (mul_ne_zero hHop hi) hEig

end Coelestis.DFT
