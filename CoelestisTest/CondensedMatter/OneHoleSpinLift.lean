import Coelestis.CondensedMatter.OneHoleSpinLift

set_option autoImplicit false
namespace Coelestis.CondensedMatter

example : oneHoleSpinHop false true (fun _ => true) = fun _ => true := by rfl

example : Function.Bijective (oneHoleSpinHop false true) :=
  oneHole_spin_hop_bijective _ _

end Coelestis.CondensedMatter
