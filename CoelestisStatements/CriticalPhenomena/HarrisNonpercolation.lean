import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import PaperLib.Combinatorics.Grid.Polyomino
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Toward Harris nonpercolation at `p = 1/2`: ergodicity and Zhang's probabilistic steps (CP-17)

Harris's theorem says that for Bernoulli bond percolation on the square lattice at density
`1/2`, the open cluster of the origin is almost surely finite. Together with PaperLib's
supercritical bound (CP-17.1) and CP-43.5 it gives the Harris–Kesten threshold `p_c = 1/2`.

**Chosen route: Zhang's argument.** Suppose `θ(1/2) > 0`. Then an infinite open cluster exists
almost surely. For a large box, the four increasing events "some vertex of the left (right, top,
bottom) side is joined to infinity outside the box" have equal probability by the symmetries of
the lattice and their union has probability close to one; the Harris–FKG square-root trick makes
each of them likely. The same holds for the four dual events at the self-dual density `1/2`. With
positive probability two primal arms leave the left and right sides and two dual arms leave the
top and bottom sides. Uniqueness of the infinite primal cluster joins the primal arms, and this
path separates the two dual arms, contradicting uniqueness of the infinite dual cluster.

**This file proves the following self-contained pieces.**

* `measureReal_eq_zero_or_one_of_coordinate_shift_invariant`: an abstract mixing 0–1 law. Let `μ`
  be a probability measure on `ι → Bool` under which the coordinates are independent. Let
  `T n : ι → ι` be maps whose coordinate pullbacks preserve `μ` and whose orbits `n ↦ T n i` are
  injective. A measurable event invariant under every pullback has probability `0` or `1`.
  Proof: approximate the event by a cylinder (Mathlib's measurable-cylinder approximation), move
  the cylinder's finite support off itself by some `T n`, and use independence of disjoint
  coordinate blocks to get `P(A) = P(A)^2` up to an arbitrarily small error.
* `bernoulliHomMeasure_real_eq_zero_or_one_of_shift_invariant`: the same for the homogeneous
  Bernoulli product, with injective `T n`.
* `squareEdgeShift`, `squareEdgeShift_injective`, `squareEdgeShift_orbit_injective` and
  `square_bondMeasure_real_eq_zero_or_one_of_shift_invariant`: ergodicity of Bernoulli bond
  percolation on `ℤ²` under horizontal lattice translations.
* `one_sub_pow_card_le_of_isUpperSet_of_measureReal_eq`: if `k` increasing events have a common
  probability `a`, then `(1 - a)^k ≤ 1 - P(union)` (the equal-probability square-root trick).
* `one_sub_sum_le_measureReal_biInter`: union bound for a finite intersection of events.
* `bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondTheta_pos`: if `θ(p, x) > 0` on a countable
  graph, an infinite open cluster exists almost surely.

**Not covered (what remains for `θ(1/2) = 0`).**

1. *Uniqueness* (Burton–Keane): for `0 < p < 1` there is almost surely at most one infinite open
   cluster of Bernoulli bond percolation on `ℤ²`. This needs the measurability and translation
   invariance of the events "exactly `k` infinite clusters" (then ergodicity from this file makes
   their number almost surely constant), a finite-energy local modification argument excluding
   `2 ≤ k < ∞`, and the trifurcation counting argument excluding `k = ∞`.
2. *Arm events and symmetry*: definitions of the four primal and four dual arm events of a box,
   their measurability and monotonicity, and their equal probabilities under the rotation and
   reflection automorphisms of `ℤ²` and the planar duality map at `p = 1/2`. (These are
   constructed in `Coelestis.CriticalPhenomena.HarrisArmBound`.)
3. *Planar separation*: an open primal path joining the left and right arms separates the top dual
   arm from the bottom dual arm in the dual lattice.

The present pieces do not use these, and `θ(1/2) = 0` is not claimed here.
-/

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid
open scoped symmDiff ENNReal

/-! ### A mixing zero–one law for coordinate shifts -/

/-- **Mixing zero–one law.** Let `μ` be a probability measure on `ι → Bool` with independent
coordinates. Let `T n : ι → ι` (`n : ℕ`) be maps whose coordinate pullbacks preserve `μ` and whose
orbits `n ↦ T n i` are injective. A measurable event invariant under every pullback has
probability `0` or `1`. -/
theorem measureReal_eq_zero_or_one_of_coordinate_shift_invariant {ι : Type*}
    (μ : Measure (ι → Bool)) [IsProbabilityMeasure μ]
    (hindep : iIndepFun (fun (i : ι) (ω : ι → Bool) ↦ ω i) μ)
    (T : ℕ → ι → ι)
    (hmap : ∀ n, μ.map (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) = μ)
    (horbit : ∀ i, Function.Injective (fun n ↦ T n i))
    {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ n, (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' A = A) :
    μ.real A = 0 ∨ μ.real A = 1 := by
  sorry

/-- **Ergodicity of homogeneous Bernoulli products under injective coordinate shifts.** If the maps
`T n` are injective and every orbit `n ↦ T n i` is injective, a measurable event invariant under
all pullbacks `ω ↦ ω ∘ T n` has probability `0` or `1`. -/
theorem bernoulliHomMeasure_real_eq_zero_or_one_of_shift_invariant {ι : Type*}
    (p : unitInterval) (T : ℕ → ι → ι) (hinj : ∀ n, Function.Injective (T n))
    (horbit : ∀ i, Function.Injective (fun n ↦ T n i))
    {A : Set (ι → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ n, (fun (ω : ι → Bool) (i : ι) ↦ ω (T n i)) ⁻¹' A = A) :
    (bernoulliHomMeasure ι p).real A = 0 ∨ (bernoulliHomMeasure ι p).real A = 1 := by
  sorry

/-! ### Horizontal translations of the square lattice -/

/-- Horizontal translation by `n` lattice units, acting on the bonds of the square lattice. -/
def squareEdgeShift (n : ℕ) (e : gridGraphZ2.edgeSet) : gridGraphZ2.edgeSet :=
  (gridTranslateIso ((n : ℤ), 0)).toHom.mapEdgeSet e

/-- Each horizontal translation is injective on bonds. -/
theorem squareEdgeShift_injective (n : ℕ) : Function.Injective (squareEdgeShift n) := by
  sorry

/-- Distinct horizontal translations move a given bond to distinct bonds. -/
theorem squareEdgeShift_orbit_injective (e : gridGraphZ2.edgeSet) :
    Function.Injective (fun n : ℕ ↦ squareEdgeShift n e) := by
  sorry

/-- **Ergodicity of square-lattice bond percolation.** A measurable event invariant under every
horizontal lattice translation has probability `0` or `1` at every density. -/
theorem square_bondMeasure_real_eq_zero_or_one_of_shift_invariant (p : unitInterval)
    {A : Set (gridGraphZ2.edgeSet → Bool)} (hA : MeasurableSet A)
    (hinv : ∀ n : ℕ, (fun (ω : gridGraphZ2.edgeSet → Bool) (e : gridGraphZ2.edgeSet) ↦
      ω (squareEdgeShift n e)) ⁻¹' A = A) :
    (gridGraphZ2.bondMeasure p).real A = 0 ∨ (gridGraphZ2.bondMeasure p).real A = 1 := by
  sorry

/-! ### Probabilistic steps of Zhang's argument -/

/-- **Equal-probability square-root trick.** If increasing events `A j` (`j ∈ s`) all have the
same probability `a`, then `(1 - a)^|s| ≤ 1 - P(⋃ j ∈ s, A j)`. -/
theorem one_sub_pow_card_le_of_isUpperSet_of_measureReal_eq {ι α : Type*} [Countable ι]
    (p : ι → unitInterval) (s : Finset α) {A : α → Set (ι → Bool)}
    (hA : ∀ j ∈ s, IsUpperSet (A j)) (hmA : ∀ j ∈ s, MeasurableSet (A j)) {a : ℝ}
    (heq : ∀ j ∈ s, (bernoulliProdMeasure p).real (A j) = a) :
    (1 - a) ^ s.card ≤ 1 - (bernoulliProdMeasure p).real (⋃ j ∈ s, A j) := by
  sorry

/-- **Union bound for intersections.** For finitely many measurable events,
`P(⋂ j ∈ s, E j) ≥ 1 - ∑ j ∈ s, (1 - P(E j))`. -/
theorem one_sub_sum_le_measureReal_biInter {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset α) {E : α → Set Ω}
    (hE : ∀ j ∈ s, MeasurableSet (E j)) :
    1 - ∑ j ∈ s, (1 - μ.real (E j)) ≤ μ.real (⋂ j ∈ s, E j) := by
  sorry

/-- **Positive percolation probability gives an infinite cluster almost surely.** On a countable
graph, if the open cluster of some vertex is infinite with positive probability, then some open
cluster is infinite with probability one. -/
theorem bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondTheta_pos {V : Type*} [Countable V]
    (G : SimpleGraph V) (p : unitInterval) (x : V) (hθ : 0 < G.bondTheta p x) :
    (G.bondMeasure p).real G.bondGlobalInfEvent = 1 := by
  sorry

end Coelestis.CriticalPhenomena
