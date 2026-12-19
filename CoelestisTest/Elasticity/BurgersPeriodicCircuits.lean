import Coelestis.Elasticity.BurgersPeriodicCircuits

/-! # A closed constant sampled path with zero displacement increments. -/
set_option autoImplicit false
namespace Coelestis.Elasticity

example (m : ℕ) : ∃ u : ℕ → ℝ,
    u 0 = (0 : ℝ) ∧ (∀ n, (u n : ℝ ⧸ (⊥ : AddSubgroup ℝ)) = 0) ∧
    (∀ n, ∃! e : ℝ, ‖e‖ < 1 ∧
      (e : ℝ ⧸ (⊥ : AddSubgroup ℝ)) = 0 ∧ e = u (n + 1) - u n) ∧
    u m - 0 ∈ (⊥ : AddSubgroup ℝ) := by
  simpa using burgers_periodic_circuit_lift (⊥ : AddSubgroup ℝ) 1
    (fun a ha hn => (hn (by simpa using ha)).elim) (fun _ => 0) m rfl 0
    (by simp) (fun _ => ⟨0, by simp⟩)

example : ((0 : ℝ) - 0) ∈ (⊥ : AddSubgroup ℝ) := by simp

end Coelestis.Elasticity
