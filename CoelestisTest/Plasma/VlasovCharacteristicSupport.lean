import Coelestis.Plasma.VlasovCharacteristicSupport

/-! Tests for `VlasovCharacteristicSupport` (PL-15).

Witness: two particles labelled by `Bool`, each of unit initial weight
(`μ = δ_true + δ_false`), start at velocities `±1` (support radius `R = 1`) and are accelerated
outward by forces `±2` (bound `M = 2`). At `t = 1` the velocities are `±3`.
Known answer: the second velocity moment is `9 + 9 = 18`, which equals the bound
`μ(univ) (R + Mt)² = 2 · 3²`, so the moment estimate is attained. -/

set_option autoImplicit false

open Coelestis.Plasma
open MeasureTheory Set

example : ‖(3 : ℝ) * 2 - (3 : ℝ) * 0‖ ≤ 3 * 2 :=
  vlasov_velocity_displacement (fun s => 3 * s) (fun _ => 3) 3 2
    (by norm_num) (fun s _ => by simpa using (hasDerivAt_id' s).const_mul 3)
    (fun _ _ => by norm_num)

/-- Velocity characteristics of the two particles. -/
private def vel : Bool → ℝ → ℝ
  | true, s => 1 + 2 * s
  | false, s => -1 - 2 * s

/-- Accelerations of the two particles. -/
private def acc : Bool → ℝ → ℝ
  | true, _ => 2
  | false, _ => -2

private noncomputable def twoParticles : Measure Bool :=
  Measure.dirac true + Measure.dirac false

private instance : IsFiniteMeasure twoParticles := by
  unfold twoParticles; infer_instance

private lemma vel_hasDerivAt (z : Bool) (s : ℝ) : HasDerivAt (vel z) (acc z s) s := by
  cases z
  · show HasDerivAt (fun s : ℝ => -1 - 2 * s) (-2) s
    simpa using ((hasDerivAt_id' s).const_mul 2).const_sub (-1)
  · show HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 s
    simpa using ((hasDerivAt_id' s).const_mul 2).const_add 1

/-- Known answer: the second velocity moment at `t = 1` is `18`. -/
private lemma moment_eq : (∫ z, ‖vel z 1‖ ^ 2 ∂twoParticles) = 18 := by
  rw [twoParticles, integral_add_measure Integrable.of_finite Integrable.of_finite,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  norm_num [vel]

/-- Witness: all hypotheses hold for the two-particle system, and the bound is attained. -/
example : (∫ z, ‖vel z 1‖ ^ 2 ∂twoParticles) ≤ twoParticles.real univ * (1 + 2 * 1) ^ 2 :=
  vlasov_characteristic_moment_bound twoParticles vel acc 2 1 1 2
    (by norm_num) (by norm_num) (by norm_num)
    (fun z s _ => vel_hasDerivAt z s)
    (fun z s _ => by cases z <;> norm_num [acc])
    (Filter.Eventually.of_forall fun z => by cases z <;> norm_num [vel])
    Integrable.of_finite

example : twoParticles.real univ * (1 + 2 * 1) ^ 2 = 18 := by
  simp [twoParticles, measureReal_def]
  norm_num
