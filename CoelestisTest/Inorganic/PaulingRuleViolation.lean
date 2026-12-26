import Coelestis.Inorganic.PaulingRuleViolation

/-! Tests for IC-12: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- Exact bond-valence sums exist whose Pauling sum at the first anion differs from its charge. -/
example : ∃ (cation anion : Fin 3 → Fin 2) (weight : Fin 3 → ℝ) (zC zA : Fin 2 → ℝ),
    (∀ a, bondValenceSum anion weight a = zA a) ∧
      bondValenceSum anion (paulingBondStrength cation zC) 0 ≠ zA 0 := by
  obtain ⟨cation, anion, weight, zC, zA, -, -, hA, h0, -, hz, -⟩ :=
    pauling_rule_fails_unequal_bonds
  refine ⟨cation, anion, weight, zC, zA, hA, ?_⟩
  rw [h0, hz]
  norm_num

/-- A rock-salt fragment, one cation bonded once to one anion with equal charges: the deviations
add up to zero. -/
example : ∑ a : Unit, (bondValenceSum (fun _ : Unit => ()) (paulingBondStrength
      (fun _ : Unit => ()) (fun _ => 2)) a - 2) = 0 := by
  have h := pauling_deviation_sum (E := Unit) (C := Unit) (A := Unit) (fun _ => ())
    (fun _ => ()) (fun _ => 2) (fun _ => 2) (fun c => ⟨(), Subsingleton.elim _ c⟩)
  rw [h]
  simp

end Coelestis.Inorganic
