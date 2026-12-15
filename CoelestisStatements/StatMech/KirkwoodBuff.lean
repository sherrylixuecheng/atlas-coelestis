import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# SM-17 · Finite-lattice Kirkwood–Buff fluctuation identity

Let a finite ensemble carry a probability mass function on configurations. Each configuration
has natural-number occupancies for each species at each of finitely many unit-volume sites.
Assume the two species under consideration have positive means constant across the sites.
The dimensionless pair distribution is the expected count of ordered pairs of distinct
particles divided by the product of the two mean occupancies. Even at the same site, two
different particles are counted. Only the identical-particle term is removed.

The covariance of the total species counts equals the sum of the pair distribution minus
one over both site indices, weighted by the density product, plus the mean total count
for equal species. Expand the two total counts and interchange the finite sums. The
removed identical-particle term yields the equal-species correction. This is the
finite counting-measure identity. Gibbs weights, continuum integrals, thermodynamic
limits and thermodynamic response derivatives are outside its scope.
-/

namespace Coelestis.StatMech

open scoped BigOperators

variable {Ω I X : Type*} [Fintype Ω] [Fintype X] [DecidableEq I] [DecidableEq X]

/-- The real expectation of an observable on the finite ensemble. -/
noncomputable def kbExpectation (p : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, (p ω).toReal * f ω

/-- The total count of a species in one configuration. -/
noncomputable def kbParticleCount (n : Ω → I → X → ℕ) (i : I) (ω : Ω) : ℝ :=
  ∑ x, (n ω i x : ℝ)

/-- Ordered distinct-particle pair density at two specified species and sites,
normalized by the product of the homogeneous mean occupancies. -/
noncomputable def kbPairDistribution (p : PMF Ω) (n : Ω → I → X → ℕ)
    (i j : I) (x y : X) (ρi ρj : ℝ) : ℝ :=
  kbExpectation p (fun ω => (n ω i x : ℝ) * (n ω j y : ℝ) -
    if i = j ∧ x = y then (n ω i x : ℝ) else 0) / (ρi * ρj)

/-- **SM-17.1.** Number covariance as a finite double sum of the connected
distinct-particle pair distribution, with the same-species self contribution. -/
theorem kirkwoodBuff_number_covariance (p : PMF Ω) (n : Ω → I → X → ℕ)
    (i j : I) (ρi ρj : ℝ) (hρi : 0 < ρi) (hρj : 0 < ρj)
    (hMeanI : ∀ x, kbExpectation p (fun ω => (n ω i x : ℝ)) = ρi)
    (hMeanJ : ∀ x, kbExpectation p (fun ω => (n ω j x : ℝ)) = ρj) :
    kbExpectation p (fun ω => kbParticleCount n i ω * kbParticleCount n j ω) -
        kbExpectation p (kbParticleCount n i) * kbExpectation p (kbParticleCount n j) =
      (if i = j then kbExpectation p (kbParticleCount n i) else 0) +
        ρi * ρj * ∑ x, ∑ y, (kbPairDistribution p n i j x y ρi ρj - 1) := by
  sorry

end Coelestis.StatMech
