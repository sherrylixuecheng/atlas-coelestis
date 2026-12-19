import Coelestis.Electromagnetism.D4hMixedHessian

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open PaulTrap3D

example : hessXY 2 1 3 = 72 := by norm_num [hessXY]

example : HasDerivAt (fun y => gradX 2 0 1 y 0) (hessXY 2 1 3) 3 :=
  (d4h_mixed_hessian 2 0 1 3 0).1

end Coelestis.Electromagnetism
