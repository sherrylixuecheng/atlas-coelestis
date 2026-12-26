import CoelestisStatements.AMOPhysics.GroundStateLatticePositivity

import Mathlib.Tactic

/-!
# AM-59 · Sharpness of lattice ground-state positivity

`discrete_gp_stationary_strict_pos` upgrades a nonnegative nonzero stationary amplitude to a
strictly positive one when all hoppings are nonnegative and the hopping graph is connected.
This module shows that three of its hypotheses cannot be dropped.

* Without `u ≥ 0`: on two sites `u = (1, −1)` is stationary with `μ = 1 + g`.
* Without `w ≥ 0`: on three sites with one negative hopping `u = (0, 1, 1)` is stationary.
* Connectivity is necessary: for given nonnegative `w` and any `g`, `μ`, strict positivity of every
  nonnegative nonzero stationary amplitude for every trap is equivalent to connectivity.

Setting: finite sites, real amplitudes, unit-coefficient cubic term. No minimization is involved.

Proof sketch: if `j` is not reachable from `i`, the indicator of the complement of the reachable
set of `i` is stationary for the trap `V_a = Σ_b w_ab u_b + μ − g` and vanishes at `i`.

Catalogue id: AM-59. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

/-- Dropping `u ≥ 0`: a sign-changing stationary amplitude on a connected two-site lattice. -/
theorem discrete_gp_sign_changing_stationary (g : ℝ) :
    ∃ (V : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (μ : ℝ) (u : Fin 2 → ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∃ i, 0 < u i) ∧
      (∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) ∧
      (∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ¬ ∀ i, 0 < u i := by
  sorry

/-- Dropping `w ≥ 0`: a nonnegative stationary amplitude with a zero on three connected sites. -/
theorem discrete_gp_negative_hopping_zero (g : ℝ) :
    ∃ (V : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (μ : ℝ) (u : Fin 3 → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      (∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) ∧
      (∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ¬ ∀ i, 0 < u i := by
  sorry

/-- For nonnegative hoppings, connectivity is equivalent to strict positivity of all nonnegative
nonzero stationary amplitudes over all traps, at any fixed interaction and chemical potential. -/
theorem discrete_gp_connected_iff_strict_pos {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (g μ : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    (∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) ↔
      ∀ (V u : ι → ℝ), (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) →
        (∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) → ∀ i, 0 < u i := by
  sorry

end Coelestis.AMOPhysics
