import Mathlib

/-!
# EA-08 · Lattice-valued closure from a periodic displacement circuit

A lattice-periodic displacement is a point of the additive quotient
E/L. If each link of a sampled path admits a representative shorter
than half the lattice separation, this representative is unique.
Summing these representatives lifts the sampled path and a closed
circuit has lift displacement in L. No atomistic interpolation or
continuum defect-core model is assumed.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open scoped BigOperators

/-- Uniqueness of short representatives in the displacement quotient. -/
theorem burgers_short_representative_unique {E : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hSeparation : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    {u v : E} (hu : ‖u‖ < r) (hv : ‖v‖ < r)
    (hClass : (u : E ⧸ L) = (v : E ⧸ L)) : u = v := by
  sorry

/-- Short edge lifts give a lift of the sampled path and lattice-valued Burgers closure. -/
theorem burgers_periodic_circuit_lift {E : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hSeparation : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : ℕ → E ⧸ L) (m : ℕ) (hClosed : q m = q 0)
    (x₀ : E) (hStart : (x₀ : E ⧸ L) = q 0)
    (hShort : ∀ n : ℕ, ∃ e : E,
      ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n) :
    ∃ lift : ℕ → E,
      lift 0 = x₀ ∧ (∀ n, (lift n : E ⧸ L) = q n) ∧
      (∀ n, ∃! e : E, ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n ∧
        e = lift (n + 1) - lift n) ∧
      lift m - x₀ ∈ L := by
  sorry

end Coelestis.Elasticity
