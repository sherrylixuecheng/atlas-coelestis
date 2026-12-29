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

/-! ### DF-29.2 · Triangle counterexample (appended 2026-12-25 by Claude Opus 5.5 medium) -/

/-- One particle on a triangle: zero site potentials and the same real off-diagonal
matrix element `t` between every pair of distinct sites, i.e. `H = t (J − I)`. -/
def triangleHopping (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ if i = j then 0 else t

/-- The normalized state `(1, −1, 0)/√2`, which vanishes on the third site. -/
noncomputable def triangleNodalState : Fin 3 → ℝ :=
  ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]

private lemma qf_triangleHopping (t : ℝ) (φ : Fin 3 → ℝ) :
    qf (triangleHopping t) φ = t * ((φ 0 + φ 1 + φ 2) ^ 2 - (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2)) := by
  simp only [qf, dotProduct, mulVec, Fin.sum_univ_three, triangleHopping]
  simp
  ring

/-- With `t > 0` every nonzero zero-sum vector is a ground state of `t (J − I)`:
its Rayleigh quotient `−t` is the lowest eigenvalue. -/
private lemma triangle_zero_sum_ground {t : ℝ} (ht : 0 < t) {φ : Fin 3 → ℝ} (hφ : φ ≠ 0)
    (hSum : φ 0 + φ 1 + φ 2 = 0) : IsGroundState (triangleHopping t) φ := by
  refine ⟨hφ, fun χ ↦ ?_⟩
  rw [qf_triangleHopping, qf_triangleHopping, hSum]
  simp only [dotProduct, Fin.sum_univ_three]
  have hS := sq_nonneg (χ 0 + χ 1 + χ 2)
  have hN : 0 ≤ φ 0 * φ 0 + φ 1 * φ 1 + φ 2 * φ 2 := by
    nlinarith [mul_self_nonneg (φ 0), mul_self_nonneg (φ 1), mul_self_nonneg (φ 2)]
  nlinarith [mul_nonneg (mul_nonneg ht.le hS) hN]

/-- **Vanishing at one site is not excluded by hopping.** On the triangle with equal
positive off-diagonal matrix elements `t`, the Hamiltonian `t (J − I)` is symmetric with
every hopping nonzero, yet the normalized ground state `(1, −1, 0)/√2` has density
`(½, ½, 0)`. The ground level is degenerate: `(1, 0, −1)` is a ground state that is not a
multiple of it. -/
theorem triangle_ground_density_vanishes {t : ℝ} (ht : 0 < t) :
    (triangleHopping t).IsSymm ∧ (∀ i j : Fin 3, i ≠ j → triangleHopping t i j ≠ 0) ∧
      triangleNodalState ⬝ᵥ triangleNodalState = 1 ∧
      IsGroundState (triangleHopping t) triangleNodalState ∧
      (fun k ↦ triangleNodalState k ^ 2) = ![1 / 2, 1 / 2, 0] ∧
      IsGroundState (triangleHopping t) ![1, 0, -1] ∧
      ∀ c : ℝ, (![1, 0, -1] : Fin 3 → ℝ) ≠ c • triangleNodalState := by
  have hs : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, triangleHopping, eq_comm]
  · intro i j hij
    simp [triangleHopping, hij, ht.ne']
  · simp only [dotProduct, Fin.sum_univ_three, triangleNodalState]
    simp
    nlinarith [hs]
  · refine triangle_zero_sum_ground ht ?_ (by simp [triangleNodalState])
    intro h
    have := congrFun h 0
    simp [triangleNodalState] at this
  · funext k
    fin_cases k <;> simp [triangleNodalState, hs]
  · refine triangle_zero_sum_ground ht ?_ (by norm_num)
    intro h
    have := congrFun h 0
    simp at this
  · intro c h
    have := congrFun h 2
    simp [triangleNodalState] at this

end Coelestis.DFT
