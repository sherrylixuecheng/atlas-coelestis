import Coelestis.CriticalPhenomena.FSSReflectionCauchySchwarz

section

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open Matrix

example : (Matrix.of fun i j : Bool => Real.exp ((if i then 1 else -1) *
    (if j then 1 else -1))).PosSemidef :=
  fss_exp_rank_one_kernel (fun i : Bool => if i then 1 else -1)

example : (Matrix.of fun _ _ : Unit => Real.exp (0 : ℝ)).PosSemidef := by
  simpa using fss_exp_rank_one_kernel (fun _ : Unit => 0)

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

#check fss_reflection_kernel_diag_nonneg

end Coelestis.CriticalPhenomena

end

section

open Matrix Coelestis.CriticalPhenomena
open scoped Matrix

example :
    let K : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1
    (((fun _ => (2 : ℝ)) ⬝ᵥ (K *ᵥ (fun _ => 3))) ^ 2) ≤
      (((fun _ => (2 : ℝ)) ⬝ᵥ (K *ᵥ (fun _ => 2))) *
       ((fun _ => (3 : ℝ)) ⬝ᵥ (K *ᵥ (fun _ => 3)))) := by
  simpa using fss_reflection_cauchy_schwarz (ι := Unit) (κ := Unit) ∅
    (fun _ => 0) (by simp) (fun _ _ => 0) (fun _ => 2) (fun _ => 3)

end
