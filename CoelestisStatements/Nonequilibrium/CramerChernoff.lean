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
  sorry

end Coelestis.Nonequilibrium
