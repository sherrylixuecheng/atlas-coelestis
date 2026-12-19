/-
Copyright (c) 2026 Tom Ole Diem. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Ole Diem
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Basic

/-! # Trace and dimension bounds for operators with a uniform lower bound -/

@[expose] public section

noncomputable section

namespace PhyslibAlpha.ProbabilisticTheory

open scoped ComplexOrder InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in

lemma le_re_inner_of_algebraMap_le {T : H →L[ℂ] H} {c : ℝ}
    (hT : algebraMap ℝ (H →L[ℂ] H) c ≤ T) {w : Set H} (b : HilbertBasis w ℂ H) (i : w) :
    c ≤ (⟪b i, T (b i)⟫_ℂ).re := by
  have h := real_inner_mono_of_le hT (b i)
  have hc : (⟪b i, (c : ℝ) • b i⟫_ℂ).re = c := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i]
    simp
  simpa [Algebra.algebraMap_eq_smul_one, hc] using h

lemma nonneg_of_algebraMap_le {T : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c)
    (hT : algebraMap ℝ (H →L[ℂ] H) c ≤ T) : 0 ≤ T :=
  le_trans (algebraMap_nonneg (H →L[ℂ] H) hc) hT

lemma finiteDimensional_of_isTraceClass_of_le {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hT : algebraMap ℝ (H →L[ℂ] H) c ≤ T) (h : IsTraceClass T) : FiniteDimensional ℂ H := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hs := Complex.reCLM.summable
    (summable_inner_of_nonneg (nonneg_of_algebraMap_le hc.le hT) h b)
  have : Finite w := Finite.of_summable_const hc
    (Summable.of_nonneg_of_le (fun _ => hc.le) (le_re_inner_of_algebraMap_le hT b) hs)
  have := Fintype.ofFinite w
  exact Module.Finite.of_basis b.toOrthonormalBasis.toBasis

lemma isTraceClass_iff_finiteDimensional_of_le {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hT : algebraMap ℝ (H →L[ℂ] H) c ≤ T) : IsTraceClass T ↔ FiniteDimensional ℂ H :=
  ⟨finiteDimensional_of_isTraceClass_of_le hc hT, fun _ => isTraceClass_of_finiteDimensional T⟩

lemma finrank_le_re_trace_div_of_le {T : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hT : algebraMap ℝ (H →L[ℂ] H) c ≤ T) (h : IsTraceClass T) :
    (Module.finrank ℂ H : ℝ) ≤ (trace T h).re / c := by
  have := finiteDimensional_of_isTraceClass_of_le hc hT h
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have : Finite w := b.orthonormal.linearIndependent.finite
  have := Fintype.ofFinite w
  rw [trace_eq_of_hilbertBasis_of_nonneg (nonneg_of_algebraMap_le hc.le hT) h b, tsum_fintype,
    Complex.re_sum, le_div_iff₀ hc, Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis]
  calc (Fintype.card w : ℝ) * c = ∑ _i : w, c := by simp
    _ ≤ ∑ i, (⟪b i, T (b i)⟫_ℂ).re :=
      Finset.sum_le_sum fun i _ => le_re_inner_of_algebraMap_le hT b i

end PhyslibAlpha.ProbabilisticTheory

end
