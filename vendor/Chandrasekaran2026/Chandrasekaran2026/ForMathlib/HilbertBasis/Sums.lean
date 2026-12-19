/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Sums over a Hilbert basis -/

@[expose] public section

namespace HilbertBasis
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma hasSum_inner_comp [CompleteSpace E] (b : HilbertBasis ι ℂ E) (U₁ U₂ : E →L[ℂ] E)
    (φ ψ : E) :
    HasSum (fun i => inner ℂ φ (U₂ (b i)) * inner ℂ (b i) (U₁ ψ))
      (inner ℂ φ ((U₂ * U₁) ψ)) := by
  have h := b.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint U₂ φ) (U₁ ψ)
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  simpa using h

lemma norm_inner_mul_inner_eq (b : HilbertBasis ι ℂ E) (x y : E) :
    (fun i => ‖inner ℂ x (b i) * inner ℂ (b i) y‖) =
      fun i => ‖b.repr x i‖ * ‖b.repr y i‖ := by
  ext i
  rw [norm_mul, b.repr_apply_apply, b.repr_apply_apply, norm_inner_symm]

lemma summable_norm_inner_mul_inner (b : HilbertBasis ι ℂ E) (x y : E) :
    Summable fun i => ‖inner ℂ x (b i) * inner ℂ (b i) y‖ := by
  rw [b.norm_inner_mul_inner_eq]
  exact lp.summable_mul (by simpa using Real.HolderConjugate.two_two) (b.repr x) (b.repr y)

lemma tsum_norm_inner_mul_inner_le (b : HilbertBasis ι ℂ E) (x y : E) :
    ∑' i, ‖inner ℂ x (b i) * inner ℂ (b i) y‖ ≤ ‖x‖ * ‖y‖ := by
  have h := lp.tsum_mul_le_mul_norm' (by simpa using Real.HolderConjugate.two_two)
    (b.repr x) (b.repr y)
  simpa only [b.norm_inner_mul_inner_eq, LinearIsometryEquiv.norm_map] using h

lemma summable_norm_inner_comp [CompleteSpace E] (b : HilbertBasis ι ℂ E)
    (U₁ U₂ : E →L[ℂ] E) (φ ψ : E) :
    Summable (fun i => ‖inner ℂ φ (U₂ (b i)) * inner ℂ (b i) (U₁ ψ)‖) := by
  simpa only [ContinuousLinearMap.adjoint_inner_left] using
    b.summable_norm_inner_mul_inner (ContinuousLinearMap.adjoint U₂ φ) (U₁ ψ)

lemma tsum_norm_inner_unitary_comp_le [CompleteSpace E] (b : HilbertBasis ι ℂ E)
    {U₁ U₂ : E →L[ℂ] E} (hU₁ : U₁ ∈ unitary (E →L[ℂ] E)) (hU₂ : U₂ ∈ unitary (E →L[ℂ] E))
    (φ ψ : E) :
    ∑' i, ‖inner ℂ φ (U₂ (b i)) * inner ℂ (b i) (U₁ ψ)‖ ≤ ‖φ‖ * ‖ψ‖ := by
  have h := b.tsum_norm_inner_mul_inner_le (ContinuousLinearMap.adjoint U₂ φ) (U₁ ψ)
  have hU₂' : ContinuousLinearMap.adjoint U₂ ∈ unitary (E →L[ℂ] E) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.star_mem hU₂
  simpa only [ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.norm_map_of_mem_unitary hU₁,
    ContinuousLinearMap.norm_map_of_mem_unitary hU₂'] using h

lemma exists_mem_orthogonal_of_finrank_lt (b : HilbertBasis ι ℂ E) (S : Finset ι)
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (h : S.card < Module.finrank ℂ V) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ i ∈ S, inner ℂ (b i) x = 0 := by
  let f : V →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun x i => inner ℂ (b i) (x : E)
      map_add' := fun x y => by ext i; simp [inner_add_right]
      map_smul' := fun c x => by ext i; simp [inner_smul_right] }
  have hk : LinearMap.ker f ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ⟨x, x.2, fun h0 => hx0 (Subtype.ext h0), fun i hi => ?_⟩
  exact congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩

lemma finrank_le_card_cheap (b : HilbertBasis ι ℂ E) {cost : ι → ℝ} {B : ℝ}
    (hcheap : Set.Finite {i | cost i ≤ B}) (V : Submodule ℂ E) [FiniteDimensional ℂ V]
    (hV : ∀ x ∈ V, Summable (fun i => cost i * ‖inner ℂ (b i) x‖ ^ 2) ∧
      ∑' i, cost i * ‖inner ℂ (b i) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    Module.finrank ℂ V ≤ hcheap.toFinset.card := by
  by_contra hlt
  obtain ⟨x, hxV, hx0, horth⟩ :=
    b.exists_mem_orthogonal_of_finrank_lt hcheap.toFinset V (not_le.1 hlt)
  have hP := b.hasSum_norm_inner_sq x
  have hle : ∀ i, B * ‖inner ℂ (b i) x‖ ^ 2 ≤ cost i * ‖inner ℂ (b i) x‖ ^ 2 := by
    intro i
    by_cases hi : cost i ≤ B
    · simp [horth i (hcheap.mem_toFinset.2 hi)]
    · exact mul_le_mul_of_nonneg_right (not_le.1 hi).le (by positivity)
  obtain ⟨j, hj⟩ : ∃ j, inner ℂ (b j) x ≠ 0 := by
    by_contra! hall
    have h0 : ‖x‖ ^ 2 = 0 := hP.unique (by simp [hall])
    exact hx0 (by simpa using h0)
  have hcj : ¬ cost j ≤ B := fun hc => hj (horth j (hcheap.mem_toFinset.2 hc))
  have hltj : B * ‖inner ℂ (b j) x‖ ^ 2 < cost j * ‖inner ℂ (b j) x‖ ^ 2 :=
    mul_lt_mul_of_pos_right (not_le.1 hcj) (by positivity)
  have hstrict : B * ‖x‖ ^ 2 < ∑' i, cost i * ‖inner ℂ (b i) x‖ ^ 2 :=
    hasSum_lt hle hltj (hP.mul_left B) (hV x hxV).1.hasSum
  linarith [(hV x hxV).2]

lemma finiteDimensional_of_cost_bound (b : HilbertBasis ι ℂ E) {cost : ι → ℝ} {B : ℝ}
    (hcheap : Set.Finite {i | cost i ≤ B}) (V : Submodule ℂ E)
    (hV : ∀ x ∈ V, Summable (fun i => cost i * ‖inner ℂ (b i) x‖ ^ 2) ∧
      ∑' i, cost i * ‖inner ℂ (b i) x‖ ^ 2 ≤ B * ‖x‖ ^ 2) :
    FiniteDimensional ℂ V := by
  have hrank : Module.rank ℂ V ≤ hcheap.toFinset.card := by
    refine rank_le fun s hs => ?_
    let W : Submodule ℂ E := (Submodule.span ℂ (s : Set V)).map V.subtype
    have hWV : W ≤ V := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hW : Module.finrank ℂ W = s.card := by
      rw [← (Submodule.equivMapOfInjective V.subtype V.injective_subtype _).finrank_eq]
      exact finrank_span_finset_eq_card hs
    have : FiniteDimensional ℂ W := Module.Finite.map _ _
    rw [← hW]
    exact b.finrank_le_card_cheap hcheap W fun x hx => hV x (hWV hx)
  exact Module.rank_lt_aleph0_iff.1 (hrank.trans_lt Cardinal.natCast_lt_aleph0)

end
end HilbertBasis
