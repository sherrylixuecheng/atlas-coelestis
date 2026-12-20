import Coelestis.QuantumFieldTheory.KleinGordonCausalCCR
namespace Coelestis.QuantumFieldTheory
example : CausalPropagator ℕ :=
  { kernel := fun x y => if x = y then 0 else if x < y then 1 else -1
    antisymm := by intro x y; by_cases h : x = y <;> simp [h, lt_or_gt_of_ne h, eq_comm]
    spacelike_zero := by intro x y h; simp [h] }
end Coelestis.QuantumFieldTheory
