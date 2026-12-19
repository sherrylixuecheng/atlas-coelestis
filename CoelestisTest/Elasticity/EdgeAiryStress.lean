import Coelestis.Elasticity.EdgeAiryStress

set_option autoImplicit false
namespace Coelestis.Elasticity

example (C : ℝ) :
    -deriv (fun r => deriv (edgeAiry C r) 0 / r) 1 = C := by
  simpa using (edgeAiry_stress C 1 0 one_pos).2.2

example (C : ℝ) : deriv (deriv (fun r => edgeAiry C r 0)) 1 = 0 := by
  simpa using (edgeAiry_stress C 1 0 one_pos).2.1

end Coelestis.Elasticity
