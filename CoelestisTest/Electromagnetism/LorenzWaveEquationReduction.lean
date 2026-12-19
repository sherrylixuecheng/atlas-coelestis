import Coelestis.Electromagnetism.LorenzWaveEquationReduction

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open ContinuumMechanics.Korn Finset

example (x : Fin 2 → ℝ) :
    (∑ i : Fin 2, pd (fun y => (-1 : ℝ) * pd (fun _ => 3) i y -
      pd (fun _ => 3) 0 y) i x) = 0 := by
  simp [pd]

example (x : Fin 2 → ℝ) : (∑ i : Fin 2, pd (fun _ => 3) i x) = 0 := by
  simp [pd]

end Coelestis.Electromagnetism
