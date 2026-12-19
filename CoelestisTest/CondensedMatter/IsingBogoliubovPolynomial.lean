import Coelestis.CondensedMatter.IsingBogoliubovPolynomial

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Matrix
open scoped Matrix

example : isingBogoliubovBlock (!![(1 : ℝ)]) (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1)) = 1 := by
  simp [isingBogoliubovBlock]

example (t : ℝ) :
    (isingBogoliubovBlock (!![(1 : ℝ)])).charpoly.eval t =
      ((!![(1 : ℝ)])ᵀ * !![(1 : ℝ)]).charpoly.eval (t ^ 2) := by
  simp [ising_bogoliubov_charpoly, Polynomial.eval_comp]

end Coelestis.CondensedMatter
