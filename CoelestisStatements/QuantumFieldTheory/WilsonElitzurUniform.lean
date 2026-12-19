import CoelestisStatements.QuantumFieldTheory.WilsonLocalElitzur

/-!
# QF-29 · Uniform bounded-source Elitzur limit on a Wilson lattice

At each finite periodic volume use the Wilson action and a source tS.
The source and the observable are bounded and continuous. Their bounds
are independent of volume, whereas Wilson-energy bounds and the
partition function can depend on volume. A zero Haar orbit average
implies that the observable vanishes in any simultaneous volume and
zero-source limit.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- The normalized real expectation in the Wilson lattice with log source tS. -/
noncomputable def wilsonSourcedExpectation (ν : Measure g.image) (β t : ℝ)
    (S A : Configuration g l → ℝ) : ℝ :=
  (∫ U, Real.exp (-β * wilsonEnergy U + t * S U) * A U ∂prior g l ν) /
    (∫ U, Real.exp (-β * wilsonEnergy U + t * S U) ∂prior g l ν)

/-- Bounded continuous source and observable imply the needed integrability.
The estimate depends on the source strength and uniform bounds only. -/
theorem wilson_elitzur_uniform_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β t : ℝ) (S A : Configuration g l → ℝ) (K M : ℝ)
    (hS : Continuous S) (hA : Continuous A) (hK : 0 ≤ K)
    (hSb : ∀ U, |S U| ≤ K) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (2 * |t| * K) - 1) * M := by
  sorry

/-- The expectations tend to zero for arbitrary volume, inverse temperature
and gauge vertex sequences when the source strength tends to zero. -/
theorem wilson_elitzur_zero_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t : ℕ → ℝ)
    (S A : ∀ n, Configuration g (L n) → ℝ) (K M : ℝ)
    (hS : ∀ n, Continuous (S n)) (hA : ∀ n, Continuous (A n)) (hK : 0 ≤ K)
    (hSb : ∀ n U, |S n U| ≤ K) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
