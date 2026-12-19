/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.OrthonormalMeasurement
public import PhyslibAlpha.ProbabilisticTheory.State.Basic

/-! # The boundary-exchange criterion for a finite area window

Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
arXiv:2611.34924v1, Appendix E. The closing functional is finite-valued on bounded operators.
The dimension estimate uses boundary exchange, positive weight on each physical unit
rank-one projection, and the cylinder lower bound. -/

@[expose] public section

namespace GeneralRelativity.CausalDiamond
namespace Exchange
noncomputable section

open ComplexOrder InnerProductSpace PhyslibAlpha.ProbabilisticTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exchange inequality `τ (a† b b† a) ≤ τ (a† a) τ (b† b)` for a positive functional. -/
def IsExchange (τ : 𝓟[ℂ, E →L[ℂ] E]) : Prop :=
  ∀ a b : E →L[ℂ] E, τ (star a * b * (star b * a)) ≤ τ (star a * a) * τ (star b * b)

/-- Under the exchange inequality, a unit rank-one projection of nonzero weight has weight at
least one. -/
lemma one_le_of_exchange {τ : 𝓟[ℂ, E →L[ℂ] E]} (hτ : IsExchange τ) {e : E} (he : ‖e‖ = 1)
    (hne : τ (rankOne ℂ e e) ≠ 0) : 1 ≤ τ (rankOne ℂ e e) := by
  set p := rankOne ℂ e e with hp
  have hstar : star p = p := by
    rw [ContinuousLinearMap.star_eq_adjoint, hp, adjoint_rankOne]
  have hidem : p * p = p := isIdempotentElem_rankOne_self he
  have h := hτ p p
  rw [hstar, hidem, hidem] at h
  have h0 : 0 ≤ τ p := by
    have := OrderHomClass.mono τ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (isPositive_rankOne_self e) : (0 : E →L[ℂ] E) ≤ p)
    rwa [map_zero] at this
  obtain ⟨r, hr⟩ : ∃ r : ℝ, τ p = r := ⟨(τ p).re, Complex.ext rfl
    (by simpa using (Complex.nonneg_iff.mp h0).2.symm)⟩
  rw [hr] at h h0 hne ⊢
  have hr0 : 0 < r := lt_of_le_of_ne (Complex.zero_le_real.mp h0)
    (fun h' => hne (by rw [← h', Complex.ofReal_zero]))
  rw [← Complex.ofReal_mul, Complex.real_le_real] at h
  rw [← Complex.ofReal_one, Complex.real_le_real]
  nlinarith

omit [CompleteSpace E] in
/-- A positive functional gives the rank-one projections of a finite orthonormal family total
weight at most its value on `1`. -/
lemma sum_rankOne_le {ι : Type*} (τ : 𝓟[ℂ, E →L[ℂ] E]) (s : Finset ι) {e : ι → E}
    (he : Orthonormal ℂ e) : ∑ i ∈ s, τ (rankOne ℂ (e i) (e i)) ≤ τ 1 := by
  have hpos := isPositive_one_sub_sum_rankOne (he.comp _ Subtype.val_injective :
    Orthonormal ℂ (fun i : s => e i))
  have h := OrderHomClass.mono τ
    (sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos))
  simp only [map_sum, Function.comp_apply] at h
  rwa [Finset.sum_coe_sort s (fun i => τ (rankOne ℂ (e i) (e i)))] at h

/-- Under the exchange inequality, a faithful positive functional bounds the size of every
finite orthonormal family by its value on `1`. -/
lemma card_le_of_exchange {τ : 𝓟[ℂ, E →L[ℂ] E]} (hτ : IsExchange τ)
    (hfaith : ∀ e : E, ‖e‖ = 1 → τ (rankOne ℂ e e) ≠ 0) {ι : Type*} (s : Finset ι)
    {e : ι → E} (he : Orthonormal ℂ e) : (s.card : ℝ) ≤ (τ 1).re := by
  have hsum := sum_rankOne_le τ s he
  have hone : ∀ i ∈ s, (1 : ℂ) ≤ τ (rankOne ℂ (e i) (e i)) := fun i _ =>
    one_le_of_exchange hτ (he.1 i) (hfaith _ (he.1 i))
  have h := (Finset.card_nsmul_le_sum s _ 1 hone).trans hsum
  rw [nsmul_eq_mul, mul_one] at h
  simpa using (Complex.le_def.mp h).1

/-- Under the exchange inequality, a faithful positive functional `τ` with `e^{-s_*} ≤ C`
makes `E` finite-dimensional with `dim E ≤ e^{s_*} Re τ C`. -/
lemma finrank_le_exp_mul_of_exchange {τ : 𝓟[ℂ, E →L[ℂ] E]} (hτ : IsExchange τ)
    (hfaith : ∀ e : E, ‖e‖ = 1 → τ (rankOne ℂ e e) ≠ 0) {C : E →L[ℂ] E} {sStar : ℝ}
    (hC : algebraMap ℝ (E →L[ℂ] E) (Real.exp (-sStar)) ≤ C) :
    FiniteDimensional ℂ E ∧ (Module.finrank ℂ E : ℝ) ≤ Real.exp sStar * (τ C).re := by
  have hτ1 : (τ 1).re ≤ Real.exp sStar * (τ C).re := by
    have h := OrderHomClass.mono τ hC
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, smul_eq_mul] at h
    have h' := (Complex.le_def.mp h).1
    rw [Complex.re_ofReal_mul] at h'
    have := Real.exp_pos sStar
    calc (τ 1).re = Real.exp sStar * (Real.exp (-sStar) * (τ 1).re) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp sStar * (τ C).re := by gcongr
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  have hcard : ∀ s : Finset w, (s.card : ℝ) ≤ (τ 1).re := fun s =>
    card_le_of_exchange hτ hfaith s b.orthonormal
  have hfin : Finite w := by
    by_contra hw
    have : Infinite w := not_finite_iff_infinite.mp hw
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq w (⌈(τ 1).re⌉₊ + 1)
    have := hcard s
    rw [hs] at this
    push_cast at this
    linarith [Nat.le_ceil (τ 1).re]
  have := Fintype.ofFinite w
  refine ⟨Module.Finite.of_basis b.toOrthonormalBasis.toBasis, ?_⟩
  rw [Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]
  simpa [Finset.card_univ] using (hcard Finset.univ).trans hτ1

end
end Exchange
end GeneralRelativity.CausalDiamond
