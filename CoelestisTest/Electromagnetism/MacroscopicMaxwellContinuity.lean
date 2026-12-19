import Coelestis.Electromagnetism.MacroscopicMaxwellContinuity

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset

example (x : Fin 4 → ℝ) :
    pd (fun _ => 1) 0 x + (∑ _i : Fin 3, pd (fun _ => 0) 0 x) = 0 := by
  simp [pd]

example (i : Fin 3) : ((fun _ : Fin 3 => fun _ : Fin 4 → ℝ => (0 : ℝ)) i) =
    pd (fun _ => 0) (i + 1).succ - pd (fun _ => 0) (i + 2).succ - pd (fun _ => 0) 0 := by
  funext x
  simp [pd]

end Coelestis.Electromagnetism
