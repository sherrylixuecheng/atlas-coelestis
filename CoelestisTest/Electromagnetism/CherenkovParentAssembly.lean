import Coelestis.Electromagnetism.CherenkovParentAssembly

set_option autoImplicit false
namespace CoelestisTest.Electromagnetism
open Coelestis.Electromagnetism

example : (0 : ℝ) < 1 := by norm_num
#check cherenkov_parent_frank_tamm

end CoelestisTest.Electromagnetism
