import Coelestis.GeneralRelativity.LovelockCyclicIndexVanishing

/-! GR-15 known-answer checks for the coincident and cyclic slot patterns. -/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

example (a r : ℝ) : (r - r) * a = 0 := by
  exact lovelock_cyclic_three_equal (fun a b c _ => (b - c) * a)
    (fun _ _ _ _ => by ring) a r


/-- A quadratic cyclic form `F a b c d = a (b c − c d)`: it satisfies the cyclic identity and is
not identically zero (`F 1 1 2 0 = 2`), yet the theorem forces `F 2 3 3 3 = 0`. -/
example : (fun a b c d : ℝ => a * (b * c - c * d)) 1 1 2 0 = 2 ∧
    (fun a b c d : ℝ => a * (b * c - c * d)) 2 3 3 3 = 0 := by
  refine ⟨by norm_num, ?_⟩
  exact lovelock_cyclic_three_equal (fun a b c d : ℝ => a * (b * c - c * d))
    (fun _ _ _ _ => by ring) 2 3

end Coelestis.GeneralRelativity
