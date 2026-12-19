import Coelestis.CriticalPhenomena.LeeYangAsano

/-!
# CP-08 · Asano contraction on an arbitrary finite coefficient array

A variable is labelled by a binary occupation. Identifying two
half-edge occupations retains exactly their equal-occupation
coefficients and drops the second variable. Open-disc stability is
preserved by this operation on the full binary coefficient array,
so it can be applied to successive half-edge merges. The separate
edge polynomial lemma proves stability for a ferromagnetic bond.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CriticalPhenomena

noncomputable def leeYangCoeffEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (C : (ι → Bool) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ σ : ι → Bool, C σ * ∏ k ∈ S, if σ k then z k else 1

theorem leeYang_coefficient_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (C : (ι → Bool) → ℂ)
    (hstab : ∀ z : ι → ℂ, (∀ k, ‖z k‖ < 1) → leeYangCoeffEval S C z ≠ 0)
    (z : ι → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    leeYangCoeffEval (S.erase j) (fun σ => if σ i = σ j then C σ else 0) z ≠ 0 := by
  classical
  let R := (S.erase j).erase i
  let d (σ : ι → Bool) :=
    C σ * ∏ k ∈ R, if σ k then z k else 1
  let coeff (b c : Bool) := ∑ σ : ι → Bool, if σ i = b ∧ σ j = c then d σ else 0
  have hie : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have ham (u v : ℂ) :
      leeYangCoeffEval S C (Function.update (Function.update z i u) j v) =
        coeff false false + coeff true false * u +
          (coeff false true + coeff true true * u) * v := by
    simp only [leeYangCoeffEval, coeff, add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.prod_erase_mul S _ hj, ← Finset.prod_erase_mul (S.erase j) _ hie]
    have hRest :
        (∏ k ∈ R, if σ k then Function.update (Function.update z i u) j v k else 1) =
          ∏ k ∈ R, if σ k then z k else 1 := by
      apply Finset.prod_congr rfl
      intro k hk
      have hki := (Finset.mem_erase.mp hk).1
      have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [Function.update_of_ne, hki, hkj]
    change C σ *
        (((∏ k ∈ R, if σ k then Function.update (Function.update z i u) j v k else 1) *
          (if σ i then Function.update (Function.update z i u) j v i else 1)) *
          (if σ j then Function.update (Function.update z i u) j v j else 1)) = _
    rw [hRest]
    cases bi : σ i <;> cases bj : σ j <;>
      simp [bi, bj, d, Function.update_of_ne hij] <;> ring
  have hmerged :
      leeYangCoeffEval (S.erase j) (fun σ => if σ i = σ j then C σ else 0) z =
        coeff false false + coeff true true * z i := by
    simp only [leeYangCoeffEval, coeff, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.prod_erase_mul (S.erase j) _ hie]
    change (if σ i = σ j then C σ else 0) *
      ((∏ k ∈ R, if σ k then z k else 1) * (if σ i then z i else 1)) = _
    cases bi : σ i <;> cases bj : σ j <;> simp [bi, bj, d] <;> ring
  rw [hmerged]
  refine leeYang_asano_contract (coeff false false) (coeff true false) (coeff false true)
    (coeff true true) ?_ (z i) (hz i)
  intro u v hu hv
  rw [← ham]
  apply hstab
  intro k
  by_cases hkj : k = j
  · simp [hkj, hv]
  by_cases hki : k = i
  · subst k
    simpa only [Function.update_of_ne hij, Function.update_self] using hu
  · simpa only [Function.update_of_ne hkj, Function.update_of_ne hki] using hz k

theorem leeYang_ferromagnetic_edge_stable (a : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (x y : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 + (a : ℂ) * x + ((a : ℂ) + x) * y ≠ 0 := by
  have hx₂ : Complex.normSq x < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < 1 + ‖x‖ by positivity)]
  have hdiff :
      Complex.normSq (1 + (a : ℂ) * x) - Complex.normSq ((a : ℂ) + x) =
        (1 - a ^ 2) * (1 - Complex.normSq x) := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im]
    ring
  have hsq : ‖(a : ℂ) + x‖ ^ 2 ≤ ‖1 + (a : ℂ) * x‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, ← sub_nonneg, hdiff]
    exact mul_nonneg (by nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ha₁)])
      (sub_nonneg.mpr hx₂.le)
  have hn : ‖(a : ℂ) + x‖ ≤ ‖1 + (a : ℂ) * x‖ := by
    by_contra! h
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0))
  have hax : ‖(a : ℂ) * x‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha₀]
    exact (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg x)).trans_lt (by simpa using hx)
  have h₀ : 1 + (a : ℂ) * x ≠ 0 := by
    intro h
    have he : (a : ℂ) * x = -1 := by linear_combination h
    simp [he] at hax
  have hsmall : ‖(a : ℂ) + x‖ * ‖y‖ < ‖1 + (a : ℂ) * x‖ := by
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg y)).trans_lt
      (by simpa using mul_lt_mul_of_pos_left hy (norm_pos_iff.mpr h₀))
  intro h
  have he : 1 + (a : ℂ) * x = -(((a : ℂ) + x) * y) := by linear_combination h
  have hnorm := congrArg (fun z : ℂ => ‖z‖) he
  rw [norm_neg, norm_mul] at hnorm
  exact hsmall.ne hnorm.symm

end Coelestis.CriticalPhenomena
