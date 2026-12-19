import Coelestis.Microstructure.CahnHilliardEnergyBalance

open Coelestis.Microstructure

-- At the quadratic well minimum, all field and flux derivatives can vanish together.
example : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := by
  simpa using cahnHilliard_energy_flux_derivative
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0 0
    (hasDerivAt_const 0 0) (hasDerivAt_const 0 0) (hasDerivAt_const 0 0)
    (hasDerivAt_const 0 0) (by norm_num)

-- Nonzero chemical-potential gradient contributes its square to the flux derivative.
example : HasDerivAt (fun x : ℝ => 2 * x * 2) 4 0 := by
  have h := cahnHilliard_energy_flux_derivative
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun x => 2 * x) (fun _ => 2) 0 0 0
    (hasDerivAt_const 0 0) (hasDerivAt_const 0 0)
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).congr_deriv (by norm_num))
    (hasDerivAt_const 0 2) (by norm_num)
  norm_num at h
  exact h
