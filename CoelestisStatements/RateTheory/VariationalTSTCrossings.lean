import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# RT-06 · Variational transition-state theory bound from trajectory crossings

**Theory.** Transition-state theory (Wigner 1938; Horiuti 1938) estimates the reaction rate by the
one-way flux of trajectories crossing a dividing surface from the reactant to the product side.
Every reactive trajectory crosses the surface forward at least once, so the one-way flux counts
every reactive trajectory at least once and the TST rate bounds the exact rate from above, for
every dividing surface. Equality holds exactly when no reactive trajectory recrosses and no
non-reactive trajectory crosses. The best bound is the smallest one over all surfaces (variational
TST, Keck 1967).

**Setting (version).** Discrete time, one reaction coordinate, a finite weighted ensemble.
A trajectory is a finite sequence `x 0, …, x T` of reals (`x : ℕ → ℝ`, length `T`; values beyond
`T` are ignored). A dividing surface is a threshold `s`; the product side of `s` is `s ≤ y`. A step
`i < T` is a forward crossing of `s` if `x i < s ≤ x (i+1)` and a backward crossing if
`x (i+1) < s ≤ x i`. With region boundaries `a ≤ b`, a trajectory is reactive if it starts in the
reactant region (`x 0 < a`) and ends in the product region (`b < x T`); admissible surfaces are
`s ∈ [a, b]`. The ensemble is a finite type `ι` of trajectories `X i` with lengths `T i` and
nonnegative weights `w i` (explicit hypothesis `hW`). The exact rate numerator is the reactive
weight `∑ w i [i reactive]`; the TST rate numerator through `s` is the forward-crossing flux
`∑ w i · #forward_i(s)`.

**Results (all derived; no rate inequality is assumed).** Statements; proofs in
`Coelestis/RateTheory/VariationalTSTCrossings.lean`, same names.
* `crossings_telescope`: `#forward − #backward = [s ≤ x T] − [s ≤ x 0]` for any trajectory.
* `reactive_forward_eq`, `one_le_forwardCrossings_of_reactive`: a reactive trajectory has
  `#forward(s) = #backward(s) + 1 ≥ 1` for every `s ∈ [a, b]`.
* `reactiveFlux_le_tstFlux`: the TST upper bound `k ≤ k_TST(s)` for every `s ∈ [a, b]`.
* `reactiveFlux_eq_tstFlux_iff`: equality iff every positive-weight trajectory crosses forward
  exactly once if reactive and never if not; `reactiveFlux_eq_tstFlux_iff_of_start`: when all
  trajectories start in the reactant region, equality iff no positive-weight trajectory crosses
  backward and every positive-weight trajectory with a forward crossing is reactive.
* `reactiveFlux_le_iInf_tstFlux`: the variational bound `k ≤ ⨅ s ∈ [a, b], k_TST(s)`.
* `tstFlux_range_finite`, `exists_variational_surface`: `k_TST` takes finitely many values, so the
  infimum over `[a, b]` is attained at some surface `s*`, which still bounds `k`.

**Proof sketch.** Per step, `[fwd] − [bwd] = side(x (i+1)) − side(x i)`; summing telescopes.
Reactivity fixes the two end sides. Termwise `w i [reactive] ≤ w i · #forward` and summation give
the bound; equality of a sum of termwise inequalities holds iff every term is equal. Forward counts
are bounded by the lengths, so the flux factors through a finite set of count vectors.

**Not covered.** Continuous-time or phase-space dynamics and the equilibrium (Boltzmann) weighting
that turns the one-way flux into a free-energy expression; multidimensional or curved dividing
surfaces; the free-energy form `C exp(−βW(s))` of the one-dimensional TST rate; quantum
(tunnelling) violations; microcanonical VTST; transmission-coefficient corrections; normalization
by the reactant population.

Catalogue id: RT-06. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Finset

/-- Side indicator of the dividing surface `s`: `1` on the product side `s ≤ y`, `0` on the
reactant side `y < s`. -/
noncomputable def productSide (s y : ℝ) : ℤ := if s ≤ y then 1 else 0

/-- Number of forward crossings of the surface `s` by the trajectory `x 0, …, x T`: steps `i < T`
with `x i < s ≤ x (i+1)`. -/
noncomputable def forwardCrossings (x : ℕ → ℝ) (T : ℕ) (s : ℝ) : ℕ :=
  ((range T).filter (fun i => x i < s ∧ s ≤ x (i + 1))).card

/-- Number of backward crossings of the surface `s` by the trajectory `x 0, …, x T`: steps `i < T`
with `x (i+1) < s ≤ x i`. -/
noncomputable def backwardCrossings (x : ℕ → ℝ) (T : ℕ) (s : ℝ) : ℕ :=
  ((range T).filter (fun i => s ≤ x i ∧ x (i + 1) < s)).card

/-- A trajectory `x 0, …, x T` is reactive for the region boundaries `a ≤ b` if it starts in the
reactant region `x 0 < a` and ends in the product region `b < x T`. -/
abbrev IsReactive (a b : ℝ) (x : ℕ → ℝ) (T : ℕ) : Prop := x 0 < a ∧ b < x T

/-- Exact rate numerator of a finite weighted ensemble: the total weight of reactive
trajectories. -/
noncomputable def reactiveFlux {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) : ℝ :=
  ∑ i, if IsReactive a b (X i) (T i) then w i else 0

/-- TST rate numerator through the surface `s`: the weighted one-way forward-crossing flux. -/
noncomputable def tstFlux {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → ℕ → ℝ) (T : ι → ℕ)
    (s : ℝ) : ℝ :=
  ∑ i, w i * (forwardCrossings (X i) (T i) s : ℝ)

/-- Telescoping identity: forward minus backward crossings equals the change of side between the
end points. -/
theorem crossings_telescope (x : ℕ → ℝ) (T : ℕ) (s : ℝ) :
    (forwardCrossings x T s : ℤ) - backwardCrossings x T s =
      productSide s (x T) - productSide s (x 0) := by
  sorry

/-- A reactive trajectory crosses every admissible surface forward exactly once more than
backward. -/
theorem reactive_forward_eq (a b s : ℝ) (x : ℕ → ℝ) (T : ℕ) (hReact : IsReactive a b x T)
    (hsa : a ≤ s) (hsb : s ≤ b) :
    forwardCrossings x T s = backwardCrossings x T s + 1 := by
  sorry

/-- A reactive trajectory crosses every admissible surface forward at least once. -/
theorem one_le_forwardCrossings_of_reactive (a b s : ℝ) (x : ℕ → ℝ) (T : ℕ)
    (hReact : IsReactive a b x T) (hsa : a ≤ s) (hsb : s ≤ b) :
    1 ≤ forwardCrossings x T s := by
  sorry

/-- TST upper bound: for nonnegative weights, the reactive weight is at most the one-way
forward-crossing flux through every admissible surface. -/
theorem reactiveFlux_le_tstFlux {ι : Type*} [Fintype ι] (a b s : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hsa : a ≤ s) (hsb : s ≤ b) :
    reactiveFlux a b w X T ≤ tstFlux w X T s := by
  sorry

/-- Equality in the TST bound holds iff every positive-weight trajectory crosses `s` forward
exactly once if it is reactive and not at all if it is not. -/
theorem reactiveFlux_eq_tstFlux_iff {ι : Type*} [Fintype ι] (a b s : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hsa : a ≤ s) (hsb : s ≤ b) :
    reactiveFlux a b w X T = tstFlux w X T s ↔
      ∀ i, 0 < w i →
        forwardCrossings (X i) (T i) s = if IsReactive a b (X i) (T i) then 1 else 0 := by
  sorry

/-- When every trajectory starts in the reactant region, equality in the TST bound holds iff no
positive-weight trajectory crosses `s` backward (no recrossing) and every positive-weight
trajectory that crosses `s` forward is reactive. -/
theorem reactiveFlux_eq_tstFlux_iff_of_start {ι : Type*} [Fintype ι] (a b s : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hsa : a ≤ s) (hsb : s ≤ b)
    (hStart : ∀ i, X i 0 < a) :
    reactiveFlux a b w X T = tstFlux w X T s ↔
      ∀ i, 0 < w i → backwardCrossings (X i) (T i) s = 0 ∧
        (0 < forwardCrossings (X i) (T i) s → IsReactive a b (X i) (T i)) := by
  sorry

/-- Variational TST bound: the reactive weight is at most the infimum of the TST flux over all
admissible surfaces. -/
theorem reactiveFlux_le_iInf_tstFlux {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hab : a ≤ b) :
    reactiveFlux a b w X T ≤ ⨅ s : Set.Icc a b, tstFlux w X T s := by
  sorry

/-- The TST flux takes only finitely many values as the surface varies. -/
theorem tstFlux_range_finite {ι : Type*} [Fintype ι] (w : ι → ℝ) (X : ι → ℕ → ℝ)
    (T : ι → ℕ) : (Set.range (tstFlux w X T)).Finite := by
  sorry

/-- The variational infimum is attained: some admissible surface `s*` minimizes the TST flux over
`[a, b]`, its flux equals the infimum, and it bounds the reactive weight. -/
theorem exists_variational_surface {ι : Type*} [Fintype ι] (a b : ℝ) (w : ι → ℝ)
    (X : ι → ℕ → ℝ) (T : ι → ℕ) (hW : ∀ i, 0 ≤ w i) (hab : a ≤ b) :
    ∃ sStar ∈ Set.Icc a b,
      (∀ s ∈ Set.Icc a b, tstFlux w X T sStar ≤ tstFlux w X T s) ∧
      tstFlux w X T sStar = (⨅ s : Set.Icc a b, tstFlux w X T s) ∧
      reactiveFlux a b w X T ≤ tstFlux w X T sStar := by
  sorry

end Coelestis.RateTheory
