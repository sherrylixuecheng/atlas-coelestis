import Coelestis.Plasma.WoltjerTorusGalerkinExpansion

/-!
# Real reconstruction checks

The zero field is solenoidal and mean-zero. A real transverse first cosine
mode has second component one on the unit-cell origin.
-/

set_option autoImplicit false

open LerayHopf Matrix

namespace Coelestis.Plasma

example : DivFreeL2 (0 : L2VF) ∧
    ∀ i, mFourierCoeff3 (L2VF_projComponentC i (0 : L2VF)) 0 = 0 := by
  simp [DivFreeL2, mFourierCoeff3]

example :
    woltjerSynthesis (fun _ : Unit => woltjerWaveVector ![1, 0, 0])
      (fun _ => (![0, 1, 0], 0)) 0 1 = 1 := by
  simp [woltjerSynthesis]

end Coelestis.Plasma
