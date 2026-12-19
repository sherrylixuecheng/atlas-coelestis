import Coelestis.GeneralRelativity.LovelockAffineJet

open Set Filter Topology
namespace Coelestis.GeneralRelativity

example (i : Fin 10 → Fin 4) : ∃ y, 2 < (Finset.univ.filter fun j => i j = y).card :=
  Fintype.exists_lt_card_fiber_of_mul_lt_card i (n := 2) (by simp)

example : (fun _ : Fin 10 → Fin 4 => (0 : ℝ)) (fun _ => 0) = 0 :=
  lovelock_ten_slot_zero (fun _ => 0) (fun _ _ _ => rfl) (fun _ => 0)

end Coelestis.GeneralRelativity
