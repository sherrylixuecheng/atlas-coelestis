import CoelestisStatements.Electromagnetism.AbrahamLorentzForcedResponse
import Mathlib.Tactic

/-!
# EL-27 finite-pulse test

A prescribed pulse along the first spatial coordinate, with unit mass, charge,
permittivity and light speed, gives a `C³` solution of the forced model.
At time `-1` the external force is zero while acceleration is nonzero,
and the acceleration vanishes at and after time `1`.
-/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

private noncomputable def direction : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private noncomputable def force (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  abrahamLorentzPulse t • direction

example : ∃ x : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ 3 x ∧
    (∀ t : ℝ, deriv (deriv x) t = force t + radiationReactionForce 1 1 1 x t) ∧
    force (-1) = 0 ∧ deriv (deriv x) (-1) ≠ 0 ∧
    (∀ t ≥ 1, deriv (deriv x) t = 0) := by
  have hDirection : direction ≠ 0 := by
    intro h
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simpa [direction] using hh
  have hCont : Continuous force := by
    unfold force abrahamLorentzPulse
    fun_prop
  have hCutoff (t : ℝ) (ht : 1 ≤ t) : force t = 0 := by
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by linarith) (sub_nonpos.mpr ht)
    simp [force, abrahamLorentzPulse, max_eq_left h]
  have hK : 0 < radiationReactionCoeff 1 1 1 := by
    unfold radiationReactionCoeff
    positivity
  obtain ⟨hTerminal, ⟨x, hSmooth, hAccel, hODE⟩, -⟩ :=
    abrahamLorentz_forced_no_runaway (q := 1) (ε₀ := 1) (c := 1) (m := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 force hCont hCutoff
  obtain ⟨hBefore, _, _, _, hAccelerates⟩ :=
    abrahamLorentz_preacceleration_pulse hK (m := 1) (by norm_num) direction hDirection
      (t := -1) (by norm_num)
  refine ⟨x, hSmooth, fun t => ?_, hBefore, ?_, ?_⟩
  · simpa using hODE t
  · rw [hAccel]
    exact hAccelerates
  · rw [hAccel]
    exact hTerminal

end CoelestisTest.Electromagnetism
