import CoelestisStatements.Elasticity.BurgersPeriodicCircuits

/-! EA-08 periodic Burgers-circuit assembly. The human argument is the short
representative lift of Burgers (1939/1995) and Frank (1951). -/
set_option autoImplicit false
namespace Coelestis.Elasticity
theorem burgers_periodic_assembly {E : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hSeparation : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : ℕ → E ⧸ L) (m : ℕ) (hClosed : q m = q 0)
    (x₀ : E) (hStart : (x₀ : E ⧸ L) = q 0)
    (hShort : ∀ n : ℕ, ∃ e : E,
      ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n) :
    (∀ {u v : E}, ‖u‖ < r → ‖v‖ < r →
      (u : E ⧸ L) = (v : E ⧸ L) → u = v) ∧
    (∃ lift : ℕ → E, lift 0 = x₀ ∧ (∀ n, (lift n : E ⧸ L) = q n) ∧
      (∀ n, ∃! e : E, ‖e‖ < r ∧ (e : E ⧸ L) = q (n + 1) - q n ∧
        e = lift (n + 1) - lift n) ∧ lift m - x₀ ∈ L) := by
  constructor
  · intro u v hu hv hClass
    exact burgers_short_representative_unique L r hSeparation hu hv hClass
  · exact burgers_periodic_circuit_lift L r hSeparation q m hClosed x₀ hStart hShort
end Coelestis.Elasticity
