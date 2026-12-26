import Coelestis.AMOPhysics.DopplerRecoilDiffusion

/-!
# Tests for AM-14 · Doppler limit from recoil diffusion and friction relaxation

* Non-vacuity of the emission hypotheses: emission along the six cube directions with equal
  weights `1/6` has total weight `1`, zero mean axial component and axial second moment `1/3`.
* Known answers: the weak-saturation rate at `Γ = 2`, `s = 1`, `δ = 1` is `1/2`; the six-beam
  recoil heating rate with cube emission at `ℏ = k = 1`, `R = 1/2` is `2`.
* Non-vacuity of the moment equation: `m(t) = 1 − e^{−2t}` solves `m' = −2m + 2`
  (`M = β = 1`, `H = 2`), and `m/M → 1`.
* Non-vacuity of the headline hypotheses: the stationary moment `H M/(2β)` at `ℏ = Γ = k = s = 1`,
  `δ = −1/2`, `M = 1`, with cube emission.
-/

set_option autoImplicit false

open Filter Topology

namespace CoelestisTest.AMOPhysics.DopplerRecoilDiffusion

open Coelestis.AMOPhysics

/-- Equal weights on the six cube emission directions. -/
noncomputable def cubeWeight : Fin 6 → ℝ := fun _ => 1 / 6

lemma cube_sum : ∑ j, cubeWeight j = 1 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cubeWeight]
  norm_num

lemma cube_mean : ∑ j, cubeWeight j * molassesBeamAxial j = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cubeWeight, molassesBeamAxial,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

lemma cube_second : ∑ j, cubeWeight j * molassesBeamAxial j ^ 2 = 1 / 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cubeWeight, molassesBeamAxial,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

/-- Known answer: the weak-saturation scattering rate at `Γ = 2`, `s = 1`, `δ = 1`. -/
example : beamScatteringRate 2 1 1 = 1 / 2 := by
  norm_num [beamScatteringRate]

/-- Known answer: six-beam recoil heating with cube emission at `ℏ = k = 1`, `R = 1/2`. -/
example : recoilHeatingRate 1 1 (1 / 2) cubeWeight molassesBeamAxial = 2 := by
  rw [recoil_heating_rate_eq 1 1 (1 / 2) cubeWeight molassesBeamAxial cube_sum cube_mean
    cube_second]
  norm_num

lemma relax_hasDerivAt (t : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-(2 * y)))
      (-(2 * 1 / 1) * (1 - Real.exp (-(2 * t))) + 2) t := by
  refine ((((hasDerivAt_id' t).const_mul 2).neg).exp.const_sub 1).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- Non-vacuity of the moment equation and the limit `m/M → H/(2β) = 1`. -/
example : Tendsto (fun t => (fun y : ℝ => 1 - Real.exp (-(2 * y))) t / 1) atTop
    (𝓝 (2 / (2 * 1))) :=
  (doppler_moment_relaxation (fun y => 1 - Real.exp (-(2 * y))) 1 1 2 one_pos one_pos
    relax_hasDerivAt).2

/-- Friction coefficient at `ℏ = Γ = k = s = 1`, `δ = −1/2`. -/
noncomputable abbrev frictionTest : ℝ := dopplerFriction 1 1 1 1 (-1 / 2)

/-- Six-beam recoil heating rate at the same parameters, with cube emission. -/
noncomputable abbrev heatingTest : ℝ :=
  recoilHeatingRate 1 1 (beamScatteringRate 1 1 (-1 / 2)) cubeWeight molassesBeamAxial

lemma frictionTest_pos : 0 < frictionTest :=
  (doppler_friction_pos_iff 1 1 1 1 (-1 / 2) one_pos one_pos one_pos one_pos).2 (by norm_num)

/-- The stationary second moment `H M/(2β)` solves the moment equation. -/
lemma stationary_hasDerivAt (t : ℝ) :
    HasDerivAt (fun _ : ℝ => heatingTest * 1 / (2 * frictionTest))
      (-(2 * frictionTest / 1) * (heatingTest * 1 / (2 * frictionTest)) + heatingTest) t := by
  refine (hasDerivAt_const t _).congr_deriv ?_
  have hTwo : 2 * frictionTest ≠ 0 := mul_ne_zero two_ne_zero frictionTest_pos.ne'
  rw [show -(2 * frictionTest / 1) * (heatingTest * 1 / (2 * frictionTest)) + heatingTest =
      heatingTest - heatingTest * ((2 * frictionTest) / (2 * frictionTest)) by ring,
    div_self hTwo]
  ring

/-- Non-vacuity of all hypotheses of the headline theorem, with the stationary moment. -/
example : Tendsto (fun t => (fun _ : ℝ => heatingTest * 1 / (2 * frictionTest)) t / 1) atTop
      (𝓝 (dopplerThermalEnergy 1 1 (-1 / 2))) ∧
    1 * 1 / 2 ≤ dopplerThermalEnergy 1 1 (-1 / 2) :=
  doppler_thermal_energy_of_recoil_relaxation cubeWeight molassesBeamAxial
    (fun _ => heatingTest * 1 / (2 * frictionTest)) 1 1 1 1 (-1 / 2) 1
    one_pos one_pos one_pos one_pos (by norm_num) one_pos cube_sum cube_mean cube_second
    stationary_hasDerivAt

end CoelestisTest.AMOPhysics.DopplerRecoilDiffusion
