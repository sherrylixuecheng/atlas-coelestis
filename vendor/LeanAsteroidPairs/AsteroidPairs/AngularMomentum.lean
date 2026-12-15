module

public import Mathlib

public section

/-!
# Asteroid-pair convergence: conditional angular-momentum exclusion

These are *conditional* algebraic lemmas, not yet a formal derivation of the
angular-momentum budget from a gravitational ODE. Their use for an asteroid
pair will require separate proofs of the physical hypotheses.
-/

namespace AsteroidPairs

/-- A uniform angular-momentum budget excludes simultaneous small separation
and small relative speed, conditional on the stated budget and cross bound. -/
theorem no_close_slow_from_angular_budget
    {V : Type*} [NormedAddCommGroup V]
    (q v h : ℝ → V) (window : Set ℝ) (t₀ : ℝ)
    (d speedLimit hmin budget : ℝ)
    (hd : 0 ≤ d) (hspeed : 0 ≤ speedLimit)
    (hinit : hmin ≤ ‖h t₀‖)
    (hvariation : ∀ t ∈ window, ‖h t₀ - h t‖ ≤ budget)
    (hcross : ∀ t ∈ window, ‖h t‖ ≤ ‖q t‖ * ‖v t‖)
    (hgap : d * speedLimit + budget < hmin) :
    ∀ t ∈ window, ¬(‖q t‖ ≤ d ∧ ‖v t‖ ≤ speedLimit) := by
  intro t ht hevent
  have hproduct : ‖q t‖ * ‖v t‖ ≤ d * speedLimit :=
    mul_le_mul hevent.1 hevent.2 (norm_nonneg _) hd
  have htriangle : ‖h t₀‖ ≤ ‖h t₀ - h t‖ + ‖h t‖ := by
    calc
      ‖h t₀‖ = ‖(h t₀ - h t) + h t‖ := by simp
      _ ≤ ‖h t₀ - h t‖ + ‖h t‖ := norm_add_le _ _
  have hvariation_t := hvariation t ht
  have hcross_t := hcross t ht
  linarith

/-- Uniformly exclude events for every admissible model (which may later
package masses, initial uncertainties, and non-gravitational vector forces). -/
theorem no_close_slow_for_all_models
    {Model V : Type*} [NormedAddCommGroup V]
    (admissible : Set Model) (q v h : Model → ℝ → V)
    (window : Set ℝ) (t₀ : ℝ)
    (d speedLimit hmin budget : ℝ)
    (hd : 0 ≤ d) (hspeed : 0 ≤ speedLimit)
    (hinit : ∀ m ∈ admissible, hmin ≤ ‖h m t₀‖)
    (hvariation : ∀ m ∈ admissible, ∀ t ∈ window,
      ‖h m t₀ - h m t‖ ≤ budget)
    (hcross : ∀ m ∈ admissible, ∀ t ∈ window,
      ‖h m t‖ ≤ ‖q m t‖ * ‖v m t‖)
    (hgap : d * speedLimit + budget < hmin) :
    ∀ m ∈ admissible, ∀ t ∈ window,
      ¬(‖q m t‖ ≤ d ∧ ‖v m t‖ ≤ speedLimit) := by
  intro m hm
  exact no_close_slow_from_angular_budget
    (q m) (v m) (h m) window t₀ d speedLimit hmin budget
    hd hspeed (hinit m hm)
    (hvariation m hm) (hcross m hm) hgap

end AsteroidPairs
