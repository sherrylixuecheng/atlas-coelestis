import Coelestis.CriticalPhenomena.FSSKernelParentAssembly
namespace Coelestis.CriticalPhenomena
example :
    (Matrix.of fun _ _ : Fin 1 => Real.exp 0).PosSemidef := by
  simpa using
    (fss_parent_reflection_kernel (S := (∅ : Finset Empty)) (J := fun _ => (0 : ℝ))
      (hJ := by simp) (u := fun _ _ => (0 : ℝ)))
#check fss_parent_reflection_kernel
end Coelestis.CriticalPhenomena
