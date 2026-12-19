import Mathlib.Analysis.Complex.Basic

/-!
# Scalar external-pole amputation (QF-122)

A reduced scalar momentum-space correlator has finitely many terms, each with simple
poles in a specified subset of the external shell offsets. Each coefficient has a
joint off-shell limit. Multiplication by all shell offsets cancels the poles and
annihilates the terms missing a pole. Division by the nonzero external overlaps
then gives the normalized full-pole coefficient.

The offsets represent `pᵢ² - mᵢ²`, and the overlaps include any constant phase used
in the pole convention. This result assumes the pole decomposition. The continuum
distributional analysis and identification with an in/out scattering matrix are
the remaining scope of QF-07.
-/

open Filter Finset
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- The normalized, simultaneous on-shell limit extracts only the term with every
external pole, along any off-shell filter obeying the coefficient and offset limits. -/
theorem scalar_lsz_full_pole_limit {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (offShell : Filter X) [NeBot offShell]
    (poleSets : Finset (Finset ι)) (hFull : univ ∈ poleSets)
    (offset : ι → X → ℂ) (overlap : ι → ℂ)
    (coefficient : Finset ι → X → ℂ) (residue : Finset ι → ℂ) (correlator : X → ℂ)
    (hOffset : ∀ i, Tendsto (offset i) offShell (𝓝 0))
    (hOffShell : ∀ᶠ x in offShell, ∀ i, offset i x ≠ 0)
    (hOverlap : ∀ i, overlap i ≠ 0)
    (hCoefficient : ∀ s ∈ poleSets, Tendsto (coefficient s) offShell (𝓝 (residue s)))
    (hCorrelator : ∀ᶠ x in offShell, correlator x =
      ∑ s ∈ poleSets, coefficient s x / ∏ i ∈ s, offset i x) :
    Tendsto (fun x => ((∏ i, offset i x) * correlator x) / ∏ i, overlap i)
      offShell (𝓝 (residue univ / ∏ i, overlap i)) := by
  sorry

end Coelestis.QuantumFieldTheory
