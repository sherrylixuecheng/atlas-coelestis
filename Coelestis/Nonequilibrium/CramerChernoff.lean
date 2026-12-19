import Mathlib.Probability.Moments.Basic

/-!
# NE-35 · Cramér–Chernoff upper bound for an i.i.d. sample

For a finite independent family of identically distributed measurable real random variables,
and any nonnegative tilt at which the exponential moment is finite, the probability that
the sample sum is at least `n * a` is bounded by `exp (-n * (t * a - cgf t))`.
Independence factors the moment-generating function and Chernoff's inequality bounds the event.
This is the finite-sample upper-tail estimate underlying Cramér's theorem. The lower
large-deviation bound and the full large-deviation principle are outside this formulation.
-/

namespace Coelestis.Nonequilibrium

open MeasureTheory ProbabilityTheory Finset

set_option autoImplicit false

theorem cramer_chernoff_upper {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (j : ι) (a t : ℝ)
    (hMeas : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (hIdent : ∀ i, IdentDistrib (X i) (X j) μ μ)
    (hMoment : Integrable (fun ω => Real.exp (t * X j ω)) μ) (ht : 0 ≤ t) :
    μ.real {ω | (Fintype.card ι : ℝ) * a ≤ ∑ i, X i ω} ≤
      Real.exp (-(Fintype.card ι : ℝ) * (t * a - cgf (X j) μ t)) := by
  have := hIndep.isProbabilityMeasure
  have hSum := hIndep.integrable_exp_mul_sum hMeas (s := univ) (t := t) fun i _ =>
    ((hIdent i).comp (measurable_const_mul t).exp).integrable_iff.mpr hMoment
  have hFactor := mgf_sum_of_identDistrib hMeas hIndep
    (s := univ) (j := j) (fun i _ k _ => (hIdent i).trans (hIdent k).symm) (mem_univ j) t
  have hBound := measure_ge_le_exp_mul_mgf ((Fintype.card ι : ℝ) * a) ht hSum
  rw [hFactor, card_univ] at hBound
  have hEvent : {ω | (Fintype.card ι : ℝ) * a ≤ ∑ i, X i ω} =
      {ω | (Fintype.card ι : ℝ) * a ≤ (∑ i, X i) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_apply]
  rw [hEvent]
  refine hBound.trans_eq ?_
  rw [cgf, ← Real.exp_log (mgf_pos hMoment), ← Real.exp_natCast_mul, ← Real.exp_add, Real.log_exp]
  congr 1
  ring

end Coelestis.Nonequilibrium
