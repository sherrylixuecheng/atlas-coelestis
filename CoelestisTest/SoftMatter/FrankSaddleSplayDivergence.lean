import Coelestis.SoftMatter.FrankSaddleSplayDivergence

/-! # Constant director and a nonzero transverse saddle-splay density. -/
set_option autoImplicit false
namespace Coelestis.SoftMatter

example : frankSaddleSplayCurrent (fun _ => 1) (fun _ _ => 0) 2 = 0 := by
  simp [frankSaddleSplayCurrent]

example : let A : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
    (∑ i, A i i) ^ 2 - ∑ j, ∑ i, A i j * A j i = 2 := by
  norm_num [Fin.sum_univ_three]

end Coelestis.SoftMatter
