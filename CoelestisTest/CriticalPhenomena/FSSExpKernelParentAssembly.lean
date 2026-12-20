import Coelestis.CriticalPhenomena.FSSExpKernelParentAssembly
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
example :
    (Matrix.of fun _ _ : Fin 1 => Real.exp 0).PosSemidef := by
  simpa using (fss_parent_exp_rank_one_kernel (u := fun _ : Fin 1 => (0 : ℝ)))
#check fss_parent_exp_rank_one_kernel
end Coelestis.CriticalPhenomena
