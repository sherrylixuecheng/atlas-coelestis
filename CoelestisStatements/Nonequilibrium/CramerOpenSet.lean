import CoelestisStatements.Nonequilibrium.CramerRestrictedProduct
import CoelestisStatements.Nonequilibrium.CramerClosedSet

/-!
# NE-18 · Cramér lower bound on arbitrary open sets

For every x in the open set and r strictly above its Legendre cost,
eventually the probability is at least exp(−nr)/2. This strict-test
form is dual to cramer_closed_set_upper. There is no assumption that
x is the mean of an exponential tilt, even at a bounded MGF endpoint.
A measurable real representative is used for the common law.
-/

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

/-- Exponential lower test for the i.i.d. sample mean. The constant 1/2
is independent of n and hence disappears on the logarithmic scale. -/
theorem cramer_open_set_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ)
    (G : Set ℝ) (hg : IsOpen G) (x : ℝ) (hxg : x ∈ G)
    (r : ℝ) (h : ∀ t ∈ integrableExpSet Y μ, t * x - cgf Y μ t < r) :
    ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ) * r) ≤
      μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ G} := by
  sorry

/-- The extended-real Legendre transform, ignoring divergent moments.
In particular, a point outside the convex support can have rate +∞. -/
noncomputable def cramerLegendre {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω → ℝ) (x : ℝ) : EReal :=
  ⨆ t : integrableExpSet Y μ, ((t.val * x - cgf Y μ t.val : ℝ) : EReal)

/-- Both large-deviation bounds in exponential-test form. The upper
bound needs two-sided exponential moments only in a neighborhood of zero.
The lower bound also covers open sets meeting the edge of the support. -/
theorem cramer_real_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (Y : Ω → ℝ) (hy : Measurable Y) (same : ∀ i, IdentDistrib (X i) Y μ μ)
    (h0 : 0 ∈ interior (integrableExpSet Y μ)) :
    (∀ F : Set ℝ, IsClosed F → ∀ r : ℝ, 0 ≤ r →
      (r : EReal) < (⨅ x : F, cramerLegendre μ Y x) →
      ∃ C : ℕ, ∀ n : ℕ, 0 < n →
        μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ F} ≤
          C * Real.exp (-(n : ℝ)*r)) ∧
    (∀ G : Set ℝ, IsOpen G → ∀ r : ℝ,
      (⨅ x : G, cramerLegendre μ Y x) < (r : EReal) →
      ∀ᶠ n : ℕ in atTop, (1/2 : ℝ) * Real.exp (-(n : ℝ)*r) ≤
        μ.real {ω | (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ∈ G}) := by
  sorry

end Coelestis.Nonequilibrium
