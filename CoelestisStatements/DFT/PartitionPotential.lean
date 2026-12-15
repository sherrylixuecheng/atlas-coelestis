import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# DF-21 · Existence and uniqueness of a partition potential at fixed occupations

The fixed-occupation lattice specialization of Elliott, Burke, Cohen and Wasserman's
fragment constrained search (Phys. Rev. A 82, 024501, equations 7 and 10–11).
Use one real density coordinate per site other than a reference site. Each fragment's
occupation fixes its density at the reference site. A linear functional on the remaining
coordinates represents the site-potential differences relative to that site. Adding a
constant to the full site potential shifts each fragment energy by a constant at fixed
occupation, so these differences specify the potential up to that constant. Each fragment
energy includes its external potential.

Assume a given constrained minimum, that each fragment density is interior to its convex
admissible set in the independent coordinates, and that each fragment energy is differentiable
there and convex on that set. Transferring density between pairs of fragments identifies
their differentials. The negative common differential is the unique site-potential functional
that makes every given density minimize its corrected fragment energy. The assumptions are on
the density functionals themselves. This version does not establish an interior constrained
minimum, smoothness of microscopic ensemble energies, or allow the occupations to vary.
-/

namespace Coelestis.DFT

open scoped BigOperators
open Set

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- The common potential supporting a smooth interior constrained minimum on a finite lattice. -/
theorem existsUnique_partitionPotential
    (energy : A → (S → ℝ) → ℝ) (admissible : A → Set (S → ℝ))
    (density : A → S → ℝ)
    (hconvex : ∀ a, ConvexOn ℝ (admissible a) (energy a))
    (hinterior : ∀ a, density a ∈ interior (admissible a))
    (hdiff : ∀ a, DifferentiableAt ℝ (energy a) (density a))
    (hmin : ∀ trial : A → S → ℝ, (∀ a, trial a ∈ admissible a) →
      (∑ a, trial a) = ∑ a, density a → (∑ a, energy a (density a)) ≤ ∑ a, energy a (trial a)) :
    ∃! potential : (S → ℝ) →L[ℝ] ℝ,
      ∀ a, IsMinOn (fun n => energy a n + potential n) (admissible a) (density a) := by
  sorry

end Coelestis.DFT
