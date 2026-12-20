import CoelestisStatements.QuantumFieldTheory.WilsonElitzurUniform
open MeasureTheory
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-! Parent assembly for Elitzur's theorem following Elitzur 1975.
Finite-volume Haar orbit cancellation and the bounded-source Wilson limit are
assembled under explicit compact-lattice and uniform boundedness hypotheses.
-/
theorem elitzur_parent_zero_source (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t : ℕ → ℝ)
    (S A : ∀ n, Configuration g (L n) → ℝ) (K M : ℝ)
    (hS : ∀ n, Continuous (S n)) (hA : ∀ n, Continuous (A n)) (hK : 0 ≤ K)
    (hSb : ∀ n U, |S n U| ≤ K) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) := by
  exact wilson_elitzur_zero_source_limit ν L v β t S A K M hS hA hK hSb hAb havg ht
end Coelestis.QuantumFieldTheory
