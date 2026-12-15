import Coelestis.ChemicalEngineering.TaylorAris

/-!
# Tests for circular-tube Taylor–Aris dispersion (CE-12)
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- With zero flow and unit molecular diffusivity, variance can grow at rate two
and the moment-balance and relaxation hypotheses hold together. -/
example : Tendsto (deriv (fun t : ℝ => 2 * t)) atTop (𝓝 (2 : ℝ)) := by
  have hBalance : ∀ᶠ t : ℝ in atTop, HasDerivAt (fun x : ℝ => 2 * x) (2 * (1 + 0)) t :=
    Eventually.of_forall fun t => by
      simpa using (hasDerivAt_id t).const_mul 2
  have hRelax : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, taylorArisShear 0 s * taylorArisCorrector 1 1 0 s)) := by
    simp [taylorArisShear]
  have h := taylor_aris_asymptotic_variance_rate (a := 1) (D := 1) (U := 0)
    one_pos one_pos (fun t => 2 * t) (fun _ => 0) hBalance hRelax
  rw [show (2 : ℝ) * (1 + 1 ^ 2 * 0 ^ 2 / (48 * 1)) = 2 by norm_num] at h
  exact h

/-- Radius two, diffusivity one, and mean speed six give effective diffusivity four. -/
example : taylorArisDispersion 2 1 6 = 4 := by
  have h := taylor_aris_dispersion (a := 2) (D := 1) (by norm_num) one_pos 6
  norm_num at h
  exact h

end Coelestis.ChemicalEngineering
