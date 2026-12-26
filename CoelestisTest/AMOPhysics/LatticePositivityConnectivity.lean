import Coelestis.AMOPhysics.LatticePositivityConnectivity

/-! AM-59 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.AMOPhysics.Test

-- Known answer: a single site is connected, so every nonnegative nonzero stationary value is
-- strictly positive (non-vacuity of the forward direction, with V + g = μ and u = 1).
example : ∀ _i : Fin 1, (0 : ℝ) < 1 :=
  (discrete_gp_connected_iff_strict_pos (ι := Fin 1) (fun _ _ => 0) 2 5 (fun _ _ => le_rfl)).mp
    (fun i j => by rw [Subsingleton.elim i j]) (fun _ => 3) (fun _ => 1)
    (fun _ => zero_le_one) ⟨0, one_pos⟩ (fun _ => by norm_num)

-- Two sites with no hopping are disconnected, so strict positivity fails for some trap.
example : ¬ ∀ (V u : Fin 2 → ℝ), (∀ i, 0 ≤ u i) → (∃ i, 0 < u i) →
    (∀ i, V i * u i - (∑ j : Fin 2, (0 : ℝ) * u j) + 1 * u i ^ 3 = 1 * u i) →
      ∀ i, 0 < u i := by
  intro h
  have hConnected := (discrete_gp_connected_iff_strict_pos (ι := Fin 2) (fun _ _ => 0) 1 1
    (fun _ _ => le_rfl)).mpr h
  rcases Relation.ReflTransGen.cases_head (hConnected 0 1) with hEq | ⟨_, hPos, _⟩
  · exact absurd hEq (by decide)
  · exact lt_irrefl _ hPos

end Coelestis.AMOPhysics.Test
