import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EM-06 · Bootstrap embedding with fixed neighbor targets

A finite family of embedded fragments is given by admissible local states, bare energy
expectations, and one-body density observables. Each overlap coordinate specifies the same
real 1-RDM component on an edge and on a neighboring center (real and imaginary components
can be indexed separately). The state type can be the unit sphere of the fragment's finite
embedded state space. Center occupations refer to a choice of centers that counts each
physical orbital once. No bath construction or density representability is assumed by the
algebraic result.

For a candidate tuple, freeze the neighboring center readings at that tuple when varying the
trial states. This gives the edge-only matching potential and also allows a common multiplier
on the center populations. With unrestricted real multipliers, exact edge-to-center matching
and total occupation follow from maximizing on the multiplier side. Minimizing on the state
side is equivalent to separately minimizing each dressed fragment energy. This characterizes
a fixed-target saddle certificate for the matching equations of Welborn, Tsuchimochi and
Van Voorhis (2016), with the global number constraint described in Liu et al. (2023,
Eqs. 8–13, doi:10.1021/acs.jctc.3c00012). It gives no existence, convergence, error or uniqueness
result for the iteration, and no statement about a joint minimization with moving targets.

Varying one state at a time isolates the corresponding dressed energy. Shifting the
multiplier vector in the direction of all residuals increases the Lagrangian by their
sum of squares, so a multiplier maximum forces every residual to vanish.
-/

namespace Coelestis.Embedding

variable {Fragment : Type*} [Fintype Fragment]
variable {State : Fragment → Type*} {Overlap : Fragment → Type*} [∀ f, Fintype (Overlap f)]

/-- Fragment energy including matching potentials on edge readings and a chemical potential
on the center population. The sign convention is addition of both terms. -/
def bootstrapDressedEnergy (energy : ∀ f, State f → ℝ)
    (edge : ∀ f, Overlap f → State f → ℝ) (population : ∀ f, State f → ℝ)
    (weights : ∀ f, Overlap f → ℝ) (μ : ℝ) (f : Fragment) (x : State f) : ℝ :=
  energy f x + (∑ a, weights f a * edge f a x) + μ * population f x

/-- Composite Lagrangian. The reference tuple K supplies frozen neighboring center entries;
only the trial tuple X supplies the varying edge entries and center populations. -/
def bootstrapLagrangian (energy : ∀ f, State f → ℝ)
    (edge : ∀ f, Overlap f → State f → ℝ) (population : ∀ f, State f → ℝ)
    (neighbor : ∀ f, Overlap f → Fragment)
    (center : ∀ f (a : Overlap f), State (neighbor f a) → ℝ) (electrons : ℝ)
    (K X : ∀ f, State f) (weights : ∀ f, Overlap f → ℝ) (μ : ℝ) : ℝ :=
  (∑ f, bootstrapDressedEnergy energy edge population weights μ f (X f)) -
    (∑ f, ∑ a, weights f a * center f a (K (neighbor f a))) - μ * electrons

/-- EM-06.1: a state tuple gives a saddle with its center targets frozen exactly when its
states minimize the dressed fragment energies and its matching and number residuals vanish. -/
theorem bootstrap_embedding_saddle_iff (energy : ∀ f, State f → ℝ)
    (edge : ∀ f, Overlap f → State f → ℝ) (population : ∀ f, State f → ℝ)
    (neighbor : ∀ f, Overlap f → Fragment)
    (center : ∀ f (a : Overlap f), State (neighbor f a) → ℝ) (electrons : ℝ)
    (K : ∀ f, State f) (weights : ∀ f, Overlap f → ℝ) (μ : ℝ) :
    ((∀ X, bootstrapLagrangian energy edge population neighbor center electrons K K weights μ ≤
        bootstrapLagrangian energy edge population neighbor center electrons K X weights μ) ∧
      (∀ weights' μ', bootstrapLagrangian energy edge population neighbor center electrons K K weights' μ' ≤
        bootstrapLagrangian energy edge population neighbor center electrons K K weights μ)) ↔
    ((∀ f (x : State f), bootstrapDressedEnergy energy edge population weights μ f (K f) ≤
          bootstrapDressedEnergy energy edge population weights μ f x) ∧
      (∀ f a, edge f a (K f) = center f a (K (neighbor f a))) ∧
      (∑ f, population f (K f)) = electrons) := by
  sorry

end Coelestis.Embedding
