import Coelestis.Elasticity.BurgersPeriodicAssembly
set_option autoImplicit false
namespace Coelestis.Elasticity.Test
example {E : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hSeparation : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : ℕ → E ⧸ L) (m : ℕ) (hClosed : q m = q 0)
    (x₀ : E) (hStart : (x₀ : E ⧸ L) = q 0)
    (hShort : ∀ n : ℕ, ∃ e : E,
      ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n) :
    ∃ lift : ℕ → E, lift m - x₀ ∈ L := by
  rcases (burgers_periodic_assembly L r hSeparation q m hClosed x₀ hStart hShort).2 with
    ⟨lift, h0, hq, he, hclose⟩
  exact ⟨lift, hclose⟩
end Coelestis.Elasticity.Test
