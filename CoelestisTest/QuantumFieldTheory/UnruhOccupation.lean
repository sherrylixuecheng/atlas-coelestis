import Coelestis.QuantumFieldTheory.UnruhOccupation

/-! Known-answer examples for QuantumFieldTheory/UnruhOccupation. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
example : HasSum (fun n : ℕ => (1 - Real.exp (-1)) * Real.exp (-1) ^ n) 1 :=
  (rindler_number_law 1 one_pos).1

example : HasSum (fun n : ℕ => (n : ℝ) * ((1 - Real.exp (-Real.log 2)) *
    Real.exp (-Real.log 2) ^ n)) 1 := by
  have h := (rindler_number_law (Real.log 2) (Real.log_pos (by norm_num))).2
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  norm_num at h
  exact h

end Coelestis.QuantumFieldTheory
