import Coelestis.Plasma.LorentzianDensityStability

set_option autoImplicit false

open Set

namespace Coelestis.Plasma

-- Constant inputs separated by one give the concrete finite-time bound at unit damping.
example :
    ‖lorentzianCausalDensityResponse 1 1 (fun _ => 1) 1 -
      lorentzianCausalDensityResponse 1 1 (fun _ => 0) 1‖ ≤ 1 + (1 - Real.exp (-1)) := by
  have h := lorentzian_causalDensityResponse_lipschitz 1 1 1 (by norm_num)
    (fun _ => 1) (fun _ => 0) continuous_const continuous_const 1 (by norm_num)
    (fun _ _ => by simp)
  simpa using h

-- With the coupling off, the nonconstant free input passes through exactly.
example (a t : ℝ) : lorentzianCausalDensityResponse a 0 (fun s => (s : ℂ)) t = (t : ℂ) := by
  simp [lorentzianCausalDensityResponse]

end Coelestis.Plasma
