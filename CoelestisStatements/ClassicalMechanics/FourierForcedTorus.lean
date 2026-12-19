import Mathlib

/-!
# CM-14 · Invariant graph for a finite nonresonant angular forcing

For H = ω·I + ∑ aₖ cos(k·θ), evaluate the periodic graph
Iⱼ = cⱼ − ∑ aₖ kⱼ cos(k·θ)/(k·ω) along θ = θ₀ + tω.
The derivative gives precisely Hamilton's force, with a uniform graph
bound displaying the divisors. Frequencies are fixed and independent
of action. No infinite Fourier series or nonlinear KAM iteration is used.
-/

set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.ClassicalMechanics

/-- Each action component along the graph solves Hamilton's equation. -/
theorem fourier_forced_torus_action {K : Type*} [Fintype K]
    (a k phase freq : K → ℝ) (hn : ∀ i, freq i ≠ 0) (c t : ℝ) :
    HasDerivAt (fun s => c - ∑ i, (a i * k i / freq i) * Real.cos (phase i + s * freq i))
      (∑ i, a i * k i * Real.sin (phase i + t * freq i)) t := by
  sorry

/-- The displacement is uniformly controlled by a weighted divisor sum. -/
theorem fourier_forced_torus_bound {K : Type*} [Fintype K]
    (a k phase freq : K → ℝ) (c t : ℝ) :
    |(c - ∑ i, (a i * k i / freq i) * Real.cos (phase i + t * freq i)) - c| ≤
      ∑ i, |a i * k i| / |freq i| := by
  sorry

end Coelestis.ClassicalMechanics
