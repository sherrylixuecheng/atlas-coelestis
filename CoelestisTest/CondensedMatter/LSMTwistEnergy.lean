import Coelestis.CondensedMatter.LSMTwistEnergy

/-! Witnesses and known answers. -/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

example (c s : Fin 4 → ℝ) : twistExchange c s 0 = ∑ j, c j := by simp [twistExchange]

example : twistExchange (N := 2) (fun _ => 1) (fun _ => 0) Real.pi = -2 := by
  norm_num [twistExchange, Fin.sum_univ_two]

end Coelestis.CondensedMatter
