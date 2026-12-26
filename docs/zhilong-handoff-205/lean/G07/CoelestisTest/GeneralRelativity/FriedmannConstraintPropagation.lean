import Coelestis.GeneralRelativity.FriedmannConstraintPropagation

/-!
# GR-29 · Tests

The propagation theorem is applied to the coasting vacuum `a = t`, `k = -1`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer: the Milne model `a = t`, `k = -1` is vacuum. -/
example (t : ℝ) : energyDefect 1 (-1) (fun s => s) (fun _ => 1) (fun _ => 0) t = 0 := by
  simp [energyDefect]

/-- The propagation theorem applied to the Milne model on `[1, 2]`. -/
example : ∀ t ∈ Set.Icc (1 : ℝ) 2,
    energyDefect 1 (-1) (fun s => s) (fun _ => 1) (fun _ => 0) t = 0 :=
  energyDefect_zero_of_initial (a₂ := fun _ => 0) (ρ₁ := fun _ => 0) (p := fun _ => 0)
    (fun t ht => by linarith [ht.1]) (fun t _ => hasDerivAt_id' t)
    (fun t _ => hasDerivAt_const t 1) (fun t _ => hasDerivAt_const t 0)
    (fun t _ => by simp) (fun t _ => by simp [pressureDefect]) (by simp [energyDefect])

/-- Known answer: the defect is nonzero for the same metric with density one. -/
example : energyDefect 1 (-1) (fun s => s) (fun _ => 1) (fun _ => 1) 1 = -1 := by
  norm_num [energyDefect]

end CoelestisTest.GeneralRelativity
