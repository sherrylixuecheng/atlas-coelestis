import Coelestis.ContinuumMechanics.BarotropicBernoulli

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set
open scoped RealInnerProductSpace

-- On the proper spatial interval [0,1], unit flow with no forces has energy 1/2.
example :
    (fun t : ℝ => (0 : ℝ) + ⟪(fun _ : ℝ => (1 : ℝ)) t, (fun _ : ℝ => (1 : ℝ)) t⟫ / 2 +
      (0 : ℝ)) (1 / 2) = 1 / 2 := by
  norm_num [real_inner_comm]

example : MapsTo (fun t : ℝ => t) (Icc 0 1) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 1) t :=
  ⟨mapsTo_id _, fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

end Coelestis.ContinuumMechanics
