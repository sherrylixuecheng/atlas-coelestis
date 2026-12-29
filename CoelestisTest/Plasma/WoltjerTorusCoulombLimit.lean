import Coelestis.Plasma.WoltjerTorusCoulombLimit

/-!
# Coulomb limit input and known modal inverse

The zero field is Fourier-solenoidal and has zero harmonic coefficient.
An independent first cosine mode gives a nonzero potential amplitude.
-/

set_option autoImplicit false

open LerayHopf Matrix

namespace Coelestis.Plasma

example : DivFreeL2 (0 : L2VF) ∧
    ∀ i, mFourierCoeff3 (L2VF_projComponentC i (0 : L2VF)) 0 = 0 := by
  simp [DivFreeL2, mFourierCoeff3]

example :
    let k : Fin 3 → ℝ := ![1, 0, 0]
    let p : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (![0, 1, 0], 0)
    (woltjerModePotential k p).2 2 = -1 := by
  norm_num [woltjerModePotential, dotProduct, Fin.sum_univ_three, cross_apply]

end Coelestis.Plasma
