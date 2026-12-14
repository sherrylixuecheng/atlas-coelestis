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
  classical
  let residual := fun f a => edge f a (K f) - center f a (K (neighbor f a))
  let numberResidual := (∑ f, population f (K f)) - electrons
  have atCandidate (u : ∀ f, Overlap f → ℝ) (v : ℝ) :
      bootstrapLagrangian energy edge population neighbor center electrons K K u v =
        (∑ f, energy f (K f)) + (∑ f, ∑ a, u f a * residual f a) + v * numberResidual := by
    simp only [bootstrapLagrangian, bootstrapDressedEnergy, residual, numberResidual,
      Finset.sum_add_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    ring
  constructor
  · rintro ⟨hstate, hmultiplier⟩
    refine ⟨?_, ?_⟩
    · intro f x
      specialize hstate (Function.update K f x)
      simp only [bootstrapLagrangian, sub_le_sub_iff_right] at hstate
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ f)] at hstate
      have rest : ∑ g ∈ Finset.univ.erase f,
          bootstrapDressedEnergy energy edge population weights μ g (Function.update K f x g) =
          ∑ g ∈ Finset.univ.erase f, bootstrapDressedEnergy energy edge population weights μ g (K g) := by
        apply Finset.sum_congr rfl
        intro g h
        rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]
      rw [Function.update_self, rest, add_le_add_iff_right] at hstate
      exact hstate
    · have perturbation := hmultiplier (fun f a => weights f a + residual f a) (μ + numberResidual)
      simp only [atCandidate, add_mul, Finset.sum_add_distrib] at perturbation
      have squareBound :
          (∑ f, ∑ a, residual f a * residual f a) + numberResidual * numberResidual ≤ 0 := by
        linarith
      have overlapNonneg : 0 ≤ ∑ f, ∑ a, residual f a * residual f a :=
        Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _
      have overlapsZero : (∑ f, ∑ a, residual f a * residual f a) = 0 := by
        linarith [mul_self_nonneg numberResidual]
      have numberZero : numberResidual = 0 := by
        nlinarith
      refine ⟨?_, sub_eq_zero.mp numberZero⟩
      intro f a
      have rowZero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun g _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (residual g b))).mp
        overlapsZero f (Finset.mem_univ _)
      have entryZero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => mul_self_nonneg (residual f b))).mp rowZero a (Finset.mem_univ _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp entryZero).elim id id)
  · rintro ⟨hstate, hedge, hnumber⟩
    have residualZero (f) (a) : residual f a = 0 := sub_eq_zero.mpr (hedge f a)
    have numberZero : numberResidual = 0 := sub_eq_zero.mpr hnumber
    refine ⟨?_, ?_⟩
    · intro X
      simp only [bootstrapLagrangian, sub_le_sub_iff_right]
      exact Finset.sum_le_sum fun f _ => hstate f (X f)
    · intro u v
      simp [atCandidate, residualZero, numberZero]

end Coelestis.Embedding
