import Mathlib.Probability.BorelCantelli
import PaperLib.Probability.Percolation.KestenSupercritical
import PaperLib.Probability.Percolation.PlanarPeierls
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Finite enclosure criterion for Harris–Kesten (CP-17)

For Bernoulli bond percolation, mutually independent measurable events with probabilities
bounded below by a common positive constant occur infinitely often almost surely. If each
event forces the open cluster of a fixed vertex to be finite, the percolation probability
at that vertex vanishes. For the square lattice at density one half, this yields the
critical threshold when combined with PaperLib's supercritical upper bound.

The construction of the required events at density one half is a separate geometric step.
-/

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

open SimpleGraph MeasureTheory ProbabilityTheory Filter Combinatorics.Grid
open scoped ENNReal

/-- Independent enclosures of uniformly positive probability force local nonpercolation. -/
theorem bondTheta_eq_zero_of_independent_enclosures {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (x : V) (A : ℕ → Set (G.edgeSet → Bool))
    (hmeas : ∀ n, MeasurableSet (A n)) (hind : iIndepSet A (G.bondMeasure p))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hprob : ∀ n, ε ≤ G.bondMeasure p (A n))
    (henclose : ∀ n ω, ω ∈ A n → (G.bondCluster ω x).Finite) :
    G.bondTheta p x = 0 := by
  sorry

/-- Events supported on pairwise disjoint blocks of Bernoulli bonds are mutually independent. -/
theorem iIndepSet_bondMeasure_of_disjoint_blocks {V : Type*} (G : SimpleGraph V)
    (p : unitInterval) (B : ℕ → Set G.edgeSet) (A : ℕ → Set (G.edgeSet → Bool))
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hsupport : ∀ n, @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (B n))
      (A n)) : iIndepSet A (G.bondMeasure p) := by
  sorry

/-- Closing the edge boundary of a finite set confines the open cluster of any vertex in it. -/
theorem square_bondCluster_finite_of_closed_boundary {ω : gridGraphZ2.edgeSet → Bool}
    {S : Set (ℤ × ℤ)} (hfin : S.Finite) {x : ℤ × ℤ} (hx : x ∈ S)
    (hclosed : ∀ e ∈ primalEdgeBoundary S, ω e = false) :
    (gridGraphZ2.bondCluster ω x).Finite := by
  sorry

/-- Disjointly supported events closing finite boundaries at density one half imply
nonpercolation at the origin of the square lattice. The finite set may depend on the configuration. -/
theorem harris_square_bondTheta_half_eq_zero_of_closed_boundaries
    (B : ℕ → Set gridGraphZ2.edgeSet) (A : ℕ → Set (gridGraphZ2.edgeSet → Bool))
    (hdisjoint : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hsupport : ∀ n, @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (B n))
      (A n))
    {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hprob : ∀ n, ε ≤ gridGraphZ2.bondMeasure ⟨1 / 2, by norm_num⟩ (A n))
    (hclosed : ∀ n ω, ω ∈ A n → ∃ S : Set (ℤ × ℤ),
      S.Finite ∧ (0, 0) ∈ S ∧ ∀ e ∈ primalEdgeBoundary S, ω e = false) :
    (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ 0 = 0 := by
  sorry

/-- Critical nonpercolation at the origin suffices for threshold equality at every vertex. -/
theorem harrisKesten_square_bondCritProb_eq_half_of_origin_nonpercolation
    (hzero : (intLatticeGraph 2).bondTheta ⟨1 / 2, by norm_num⟩ 0 = 0)
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
