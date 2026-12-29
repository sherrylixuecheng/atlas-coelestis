import Coelestis.Plasma.WoltjerTorusContinuumEquality

/-!
# First-shell equality checks

The zero torus field is admissible Fourier input. An independent
first-frequency mode realizes negative helicity and its sharp squared
magnetic norm and curl eigenvalue.
-/

set_option autoImplicit false

open LerayHopf Matrix

namespace Coelestis.Plasma

example : DivFreeL2 (0 : L2VF) ∧
    ∀ i, mFourierCoeff3 (L2VF_projComponentC i (0 : L2VF)) 0 = 0 := by
  simp [DivFreeL2, mFourierCoeff3]

example :
    let m : Unit → Fin 3 → ℤ := fun _ => ![1, 0, 0]
    let k := fun j => woltjerWaveVector (m j)
    ∃ B : Unit → (Fin 3 → ℝ) × (Fin 3 → ℝ),
      let F := woltjerSynthesis k B
      let A := woltjerSynthesis k (fun j => woltjerModePotential (k j) (B j))
      (∀ j, k j ⬝ᵥ (B j).1 = 0 ∧ k j ⬝ᵥ (B j).2 = 0) ∧
      torusIntegral (fun x => A x ⬝ᵥ F x) = -1 ∧
      torusIntegral (fun x => F x ⬝ᵥ F x) = 2 * Real.pi ∧
      ∀ x, woltjerCurl F x = (-(2 * Real.pi)) • F x := by
  simpa only [abs_neg, abs_one, mul_one, show (-1 : ℝ) < 0 by norm_num, ite_true] using
    woltjer_torus_first_mode_prescribed_helicity (-1)

end Coelestis.Plasma
