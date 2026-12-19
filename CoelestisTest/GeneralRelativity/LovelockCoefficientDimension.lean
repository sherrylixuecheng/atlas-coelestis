import Coelestis.GeneralRelativity.LovelockCoefficientDimension

/-! GR-15 dimension count for ten coefficient slots in dimension four. -/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

example (a : Fin 10 → Fin 4) :
    ∃ i j k : Fin 10, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i = a j ∧ a i = a k :=
  lovelock_three_slots_of_dimension (by decide) a

example (a : Fin 10 → Fin 4) : (fun _ : Fin 10 → Fin 4 => (0 : ℝ)) a = 0 :=
  lovelock_normal_coefficient_dimension_cutoff (n := 4) (k := 2)
    (by decide) (fun _ => 0) (fun _ _ _ _ _ _ _ _ _ => rfl) a

end Coelestis.GeneralRelativity
