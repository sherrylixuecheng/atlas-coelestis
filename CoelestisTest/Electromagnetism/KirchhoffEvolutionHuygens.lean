import Coelestis.Electromagnetism.KirchhoffEvolutionHuygens

/-!
# Tests for EL-16 · Exact shell support of the Kirchhoff evolution

The first test evaluates the formula at zero time with zero displacement. The second
uses nonzero displacement and velocity supported in a ball, at a time after the shell
has passed the center when evolving backwards.
-/

set_option autoImplicit false

open WaveEquation.Kirchhoff

namespace Coelestis.Electromagnetism.KirchhoffEvolutionHuygensTest

example (c : ℝ) (b : Space 3 → ℂ) (x : Space 3) : waveEvolution c 0 b 0 x = 0 := by
  simp [waveEvolution, wavePropagator, sphericalIntegral]

noncomputable example : ∃ f : Space 3 → ℂ, f 0 = 1 ∧ waveEvolution 1 f f (-2) 0 = 0 := by
  let f : Space 3 → ℂ := fun y => if ‖y‖ ≤ 1 then 1 else 0
  have hSupport : ∀ y : Space 3, (1 : ℝ) < ‖y - 0‖ → f y = 0 := by
    intro y hy
    rw [sub_zero] at hy
    simp [f, not_le.mpr hy]
  refine ⟨f, by simp [f], waveEvolution_eq_zero_off_shell one_pos hSupport hSupport ?_⟩
  right
  norm_num

end Coelestis.Electromagnetism.KirchhoffEvolutionHuygensTest
