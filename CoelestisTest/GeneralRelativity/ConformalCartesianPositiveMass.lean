import Coelestis.GeneralRelativity.ConformalCartesianPositiveMass

section

set_option autoImplicit false

open Coelestis.GeneralRelativity

open Filter
open scoped Topology

example : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
  conformal_weighted_flux_limit _ (fun _ => 2) (fun _ => 0) 1 2
    tendsto_const_nhds (fun _ => by norm_num) tendsto_const_nhds

end

set_option autoImplicit false

open Coelestis.GeneralRelativity

example (n : ℕ) : conformalCubeAdmMass (fun _ => 1) n = 0 := by
  simp [conformalCubeAdmMass, conformalBoxFlux, conformalPartial]
