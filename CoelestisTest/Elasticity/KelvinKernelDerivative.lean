import Coelestis.Elasticity.KelvinKernelDerivative

set_option autoImplicit false
namespace Coelestis.Elasticity

example : deriv (kelvinRay 1 0 1 1 1 1 1 1 1 1) 0 = -4 := by
  rw [kelvinRay_normal 1 0 1 1 1 1 one_pos one_pos]
  norm_num

example : deriv (kelvinRay 1 0 1 0 1 0 0 1 1 0) 0 = 1 := by
  rw [(kelvinRay_derivative 1 0 1 0 1 0 0 1 1 0 one_pos one_pos).deriv]
  norm_num

end Coelestis.Elasticity
