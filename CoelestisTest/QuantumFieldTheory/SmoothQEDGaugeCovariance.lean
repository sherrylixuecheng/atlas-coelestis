import Coelestis.QuantumFieldTheory.SmoothQEDGaugeCovariance

open Coelestis.QuantumFieldTheory

example : deriv (fun x : ℝ => Complex.exp (-(Complex.I * (x : ℂ)))) 0 + Complex.I = 0 := by
  have h := qed_smooth_matter_covariance 1 0 id (fun _ => 1) (t := 0)
    (hasDerivAt_id 0) (hasDerivAt_const 0 (1 : ℂ))
  simpa using h
