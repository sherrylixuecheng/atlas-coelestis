import Coelestis.CondensedMatter.AndersonBoundaryImpurity

/-! A boundary potential of 2 produces the decaying state (2^{-n}) at energy (5/2). -/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

example : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) :=
  (boundaryImpurity_geometric_eigenstate (1 / 2) (by norm_num) (by norm_num)).2.1

example : boundaryImpurityOp 2 (fun n : ℕ => (1 / 2 : ℝ) ^ n) 1 = 5 / 4 := by
  norm_num [boundaryImpurityOp]

end Coelestis.CondensedMatter
