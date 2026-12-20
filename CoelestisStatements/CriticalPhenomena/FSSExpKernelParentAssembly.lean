import CoelestisStatements.CriticalPhenomena.FSSReflectionCauchySchwarz
import Mathlib
set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix
namespace Coelestis.CriticalPhenomena
theorem fss_parent_exp_rank_one_kernel {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (Matrix.of fun i j => Real.exp (u i * u j)).PosSemidef := by
  exact fss_exp_rank_one_kernel u
end Coelestis.CriticalPhenomena
