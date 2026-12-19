/-
Copyright (c) 2026 Sabrina Pasterski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sabrina Pasterski
-/
module

public import Chandrasekaran2026.ForMathlib.HilbertBasis.Sums
public import Chandrasekaran2026.ForMathlib.OccupationNumbers
public import Chandrasekaran2026.ForMathlib.ProbabilisticTheory.TraceClassBounds

/-! # Dimension bounds from corner weights and focusing budgets -/

@[expose] public section

namespace GeneralRelativity
namespace CausalDiamond
noncomputable section

open PhyslibAlpha.ProbabilisticTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isTraceClass_closedCut_iff_finiteDimensional (C : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hC : algebraMap ℝ (H →L[ℂ] H) c ≤ star C * C) :
    IsTraceClass (star C * C) ↔ FiniteDimensional ℂ H :=
  isTraceClass_iff_finiteDimensional_of_le hc hC

lemma finrank_le_re_trace_closedCut_div (C : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hC : algebraMap ℝ (H →L[ℂ] H) c ≤ star C * C) (h : IsTraceClass (star C * C)) :
    (Module.finrank ℂ H : ℝ) ≤ (trace (star C * C) h).re / c :=
  finrank_le_re_trace_div_of_le hc hC h

omit [CompleteSpace H] in

lemma finiteDimensional_of_focusing {ι : Type*} (b : HilbertBasis (ι →₀ ℕ) ℂ H)
    {ν : ι → ℝ} {Qstar : ℝ} (hν : ∀ i, 0 < ν i) (hcheap : Set.Finite {i | ν i ≤ Qstar})
    (Hs : Submodule ℂ H)
    (hD : ∀ x ∈ Hs, Summable (fun n => Finsupp.weight ν n * ‖inner ℂ (b n) x‖ ^ 2) ∧
      ∑' n, Finsupp.weight ν n * ‖inner ℂ (b n) x‖ ^ 2 ≤ Qstar * ‖x‖ ^ 2) :
    FiniteDimensional ℂ Hs :=
  b.finiteDimensional_of_cost_bound (OccupationNumbers.finite_admitted hν hcheap) Hs hD

omit [CompleteSpace H] in

lemma finrank_le_card_admitted {ι : Type*} (b : HilbertBasis (ι →₀ ℕ) ℂ H)
    {ν : ι → ℝ} {Qstar : ℝ} (hν : ∀ i, 0 < ν i) (hcheap : Set.Finite {i | ν i ≤ Qstar})
    (Hs : Submodule ℂ H) [FiniteDimensional ℂ Hs]
    (hD : ∀ x ∈ Hs, Summable (fun n => Finsupp.weight ν n * ‖inner ℂ (b n) x‖ ^ 2) ∧
      ∑' n, Finsupp.weight ν n * ‖inner ℂ (b n) x‖ ^ 2 ≤ Qstar * ‖x‖ ^ 2) :
    Module.finrank ℂ Hs ≤ (OccupationNumbers.finite_admitted hν hcheap).toFinset.card :=
  b.finrank_le_card_cheap (OccupationNumbers.finite_admitted hν hcheap) Hs hD

end
end CausalDiamond
end GeneralRelativity
