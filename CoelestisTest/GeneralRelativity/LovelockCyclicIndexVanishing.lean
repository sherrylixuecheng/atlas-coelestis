import Coelestis.GeneralRelativity.LovelockCyclicIndexVanishing

/-! GR-15 known-answer checks for the coincident and cyclic slot patterns. -/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

example : (fun a b c d : ℝ => (b - c) * a) 2 1 1 1 = 0 := by norm_num

example (a r : ℝ) : (r - r) * a = 0 := by
  exact lovelock_cyclic_three_equal (fun a b c _ => (b - c) * a)
    (fun _ _ _ _ => by ring) a r

end Coelestis.GeneralRelativity
