import Mathlib

/-!
# NE-18 · Lower bounds near an exponential tilt for arbitrary real laws

Apply Mathlib's tilted-measure formulas to the actual law, which may have
atoms or a continuous component. Chebyshev under the tilted law and an
upper bound on the likelihood ratio give a finite window bound. For the
sum of n samples the first two derivatives of its cumulant scale by n.
This step concerns interior tilt centers; arbitrary slopes of the rate
function, especially at a finite MGF endpoint, require more arguments.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- A non-asymptotic lower bound. Only the tilted measure must have unit
mass, so the input may also be an unnormalized bounded restriction. -/
theorem cramer_tilted_measure_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (X : Ω → ℝ) (hx : Measurable X)
    (t d : ℝ) (ht : t ∈ interior (integrableExpSet X μ)) (hd : 0 < d) :
    1 - iteratedDeriv 2 (cgf X μ) t / d^2 ≤
      Real.exp (t * deriv (cgf X μ) t - cgf X μ t + |t| * d) *
        μ.real {w | |X w - deriv (cgf X μ) t| < d} := by
  sorry

/-- For sums with cumulant nΛ, dividing the window radius and centered
variance by the sample size gives the 1/n correction. -/
theorem cramer_sum_tilt_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ] (S : Ω → ℝ) (hs : Measurable S)
    (t δ : ℝ) (ht : t ∈ interior (integrableExpSet S μ)) (hd : 0 < δ)
    (n : ℕ) (hn : 0 < n) (a v Λ : ℝ)
    (ha : deriv (cgf S μ) t = n * a) (hv : iteratedDeriv 2 (cgf S μ) t = n * v)
    (hc : cgf S μ t = n * Λ) :
    1 - v / ((n : ℝ) * δ^2) ≤
      Real.exp ((n : ℝ) * (t * a - Λ + |t| * δ)) *
        μ.real {w | |S w / (n : ℝ) - a| < δ} := by
  sorry

/-- For i.i.d. observations all three scaling identities follow from
independence in a neighborhood of the tilt, without a finite support law. -/
theorem cramer_iid_tilt_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : ∀ i, IdentDistrib (X i) Y μ μ)
    (t δ : ℝ) (ht : t ∈ interior (integrableExpSet Y μ)) (hd : 0 < δ)
    (n : ℕ) (hn : 0 < n) :
    let a := deriv (cgf Y μ) t
    let v := iteratedDeriv 2 (cgf Y μ) t
    1 - v / ((n : ℝ) * δ^2) ≤
      Real.exp ((n : ℝ) * (t * a - cgf Y μ t + |t| * δ)) *
        μ.real {w | |(∑ i ∈ Finset.range n, X i w) / (n : ℝ) - a| < δ} := by
  sorry

end Coelestis.Nonequilibrium
