import Coelestis.Response.CoupledPerturbedHFStability

/-!
# RS-08 / RS-04 · Static field curvature of a closed-shell RHF branch

For a finite real closed-shell RHF reference in a fixed orthonormal basis,
a positive-definite CPHF Hessian gives a locally minimizing perturbed density.
Its electronic energy has a second derivative at the reference along the
real affine field direction. The static polarizability in that direction
is the negative of the energy curvature and is strictly positive exactly
when the perturbing one-body matrix couples occupied and virtual orbitals.

The proof differentiates the stationary branch energy derivative using the
exact occupied–virtual density response. This concerns one real field
direction in the stated restricted class.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ContDiff

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private lemma rhf_ov_field_contraction (V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (hV : V.IsSymm) (U : v × o → ℝ) :
    (∑ p, ∑ q, ovDensity U p q * V p q) = 2 * (voBlock V ⬝ᵥ U) := by
  simp only [Fintype.sum_sum_type, ovDensity, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, dotProduct, Fintype.sum_prod_type, voBlock]
  rw [Finset.sum_comm (s := (Finset.univ : Finset o)) (t := (Finset.univ : Finset v))]
  simp_rw [show ∀ a i, V (Sum.inl i) (Sum.inr a) = V (Sum.inr a) (Sum.inl i) from
    fun a i => hV.apply (Sum.inr a) (Sum.inl i)]
  have hSwap : (∑ a, ∑ i, U (a, i) * V (Sum.inr a) (Sum.inl i)) =
      ∑ a, ∑ i, V (Sum.inr a) (Sum.inl i) * U (a, i) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hSwap]
  ring

/-- A positive CPHF Hessian gives the inverse-Hessian field curvature of the
locally minimizing RHF branch, with an exact zero-response criterion. -/
theorem exists_rhf_locally_minimizing_branch_with_static_polarizability
    (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hh : h.IsSymm) (hV : V.IsSymm) (hERI : IsRealERI eri)
    (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hPos : (cphfMatrix ε eri).PosDef) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ, D 0 = occProj ∧
      (∀ p q, ContDiffAt ℝ 1 (fun t => D t p q) 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ),
        IsRHFSolution (rhfFock h V eri t (D t)) (D t) (Fintype.card o) ∧
        ∀ᶠ Q in 𝓝 (D t), Q.IsSymm → Q * Q = Q → Q.trace = (Fintype.card o : ℝ) →
          Q ≠ D t → rhfEnergy h V eri t (D t) < rhfEnergy h V eri t Q) ∧
      let b := voBlock V
      let α := 4 * (b ⬝ᵥ ((cphfMatrix ε eri)⁻¹ *ᵥ b))
      HasDerivAt (deriv (fun t => rhfEnergy h V eri t (D t))) (-α) 0 ∧
        0 ≤ α ∧ (α = 0 ↔ b = 0) := by
  classical
  obtain ⟨D, hD0, hSmooth, hBranch, hResponse⟩ :=
    exists_rhf_locally_minimizing_branch_of_posDef_cphf h V eri ε hh hV hERI hCanon hPos
  refine ⟨D, hD0, hSmooth, hBranch, ?_⟩
  let b := voBlock V
  let U := (cphfMatrix ε eri)⁻¹ *ᵥ b
  let α := 4 * (b ⬝ᵥ U)
  change HasDerivAt (deriv (fun t => rhfEnergy h V eri t (D t))) (-α) 0 ∧
    0 ≤ α ∧ (α = 0 ↔ b = 0)
  have hNearSmooth : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p q, ContDiffAt ℝ 1 (fun s => D s p q) t := by
    exact Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q =>
      (hSmooth p q).eventually (by simp)
  have hProj : ∀ᶠ t in 𝓝 (0 : ℝ), (D t).IsSymm ∧ D t * D t = D t :=
    hBranch.mono fun _ ht => ⟨ht.1.symm, ht.1.idem⟩
  have hFirst : deriv (fun t => rhfEnergy h V eri t (D t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => 2 * ∑ p, ∑ q, D t p q * V p q) := by
    filter_upwards [hNearSmooth, hBranch, hProj.eventually_nhds] with t hSD hSol hNearProj
    have hDD (p q : o ⊕ v) := ((hSD p q).differentiableAt (by norm_num)).hasDerivAt
    exact (hasDerivAt_rhfEnergy h V eri hERI D _ t hDD hNearProj hSol.1.comm).deriv
  have hSum : HasDerivAt (fun t => 2 * ∑ p, ∑ q, D t p q * V p q)
      (2 * ∑ p, ∑ q, ovDensity (-U) p q * V p q) 0 :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun q (_ : q ∈ Finset.univ) =>
        (hResponse p q).mul_const (V p q)).const_mul 2
  refine ⟨(hSum.congr_of_eventuallyEq hFirst).congr_deriv ?_, ?_⟩
  · rw [rhf_ov_field_contraction V hV, dotProduct_neg]
    change 2 * (2 * -(b ⬝ᵥ U)) = -(4 * (b ⬝ᵥ U))
    ring
  · by_cases hb : b = 0
    · simp [α, hb]
    · have hQuad : 0 < b ⬝ᵥ U := by
        simpa only [star_trivial] using hPos.inv.dotProduct_mulVec_pos hb
      have hα : 0 < α := mul_pos (by norm_num) hQuad
      exact ⟨hα.le, by simp [hα.ne', hb]⟩


end Coelestis.Response
