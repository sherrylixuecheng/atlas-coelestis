import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz
set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix
namespace Coelestis.CriticalPhenomena
/-- Human reference: Gaussian rank-one kernels and reflection positivity in the
FSS framework, https://doi.org/10.1007/BF01217745. -/
theorem fss_parent_exp_rank_one_kernel {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (Matrix.of fun i j => Real.exp (u i * u j)).PosSemidef :=
  fss_exp_rank_one_kernel u
end Coelestis.CriticalPhenomena
