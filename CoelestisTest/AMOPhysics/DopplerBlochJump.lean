import Coelestis.AMOPhysics.DopplerBlochJump

/-!
# Tests for AM-14 · Doppler cooling from the optical Bloch steady state and a recoil jump generator

* Known answer: at `Γ = Ω = 2`, `Δ = 0` the Bloch vector `(0, −2/3, −1/3)` is stationary, its
  excited population is `1/3`, and the Bloch rate `blochScatteringRate 2 2 0` is `2/3 = Γ ρ_ee`.
* Known answer: the jump generator on `p²` at `p = 1` with cube emission, `R = 1/2`, `β = 1`,
  `ℏ = k = M = 1` vanishes (`−2 + 2`).
* Non-vacuity of the headline hypotheses: the Dirac law at `p = 1` is stationary for
  `ℏ = Γ = k = s = 1`, `δ = −1/2`, `M = 2` with cube emission, and satisfies every hypothesis of
  `doppler_limit_of_jump_forward`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace CoelestisTest.AMOPhysics.DopplerBlochJump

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

lemma steady_vector : opticalBlochRHS 2 2 0 ![0, -2 / 3, -1 / 3] = 0 := by
  ext i
  fin_cases i <;> simp [opticalBlochRHS] <;> norm_num

/-- Known answer: the stationary excited population at `Γ = Ω = 2`, `Δ = 0` is `1/3`. -/
example : (1 + (![0, -2 / 3, -1 / 3] : Fin 3 → ℝ) 2) / 2 = 1 / 3 := by
  rw [optical_bloch_steady_excited 2 2 0 _ (by norm_num) steady_vector]
  norm_num

/-- Known answer: the Bloch rate at `Γ = 2`, `s = 2`, `Δ = 0` is `2/3`. -/
example : blochScatteringRate 2 2 0 = 2 / 3 := by
  norm_num [blochScatteringRate]

/-- Known answer: the scattering-rate theorem at `Γ = Ω = 2`, `Δ = 0`. -/
example : (2 : ℝ) * ((1 + (![0, -2 / 3, -1 / 3] : Fin 3 → ℝ) 2) / 2) = 2 / 3 := by
  rw [optical_bloch_scattering_rate 2 2 0 _ (by norm_num) steady_vector]
  norm_num [blochScatteringRate]

/-- Known answer: the generator on `p²` at `p = 1` with `R = 1/2`, `β = 1`, `ℏ = k = M = 1`. -/
example : molassesJumpGenerator (linearizedBeamRate (1 / 2) 1 1 1 1) 1 1 cubeWeight
    molassesBeamAxial (fun q => q ^ 2) 1 = 0 := by
  rw [molasses_generator_sq (1 / 2) 1 1 1 1 1 cubeWeight molassesBeamAxial one_ne_zero
    one_ne_zero one_ne_zero cube_sum cube_mean cube_second,
    recoil_heating_rate_eq 1 1 (1 / 2) cubeWeight molassesBeamAxial cube_sum cube_mean
      cube_second]
  norm_num

/-- Non-vacuity: the Dirac law at `p = 1` satisfies all hypotheses of the headline theorem. -/
example : Tendsto (fun t => (∫ p, p ^ 2 ∂(fun _ : ℝ => Measure.dirac (1 : ℝ)) t) / 2) atTop
      (𝓝 (dopplerThermalEnergy 1 1 (-1 / 2))) ∧
    1 * 1 / 2 ≤ dopplerThermalEnergy 1 1 (-1 / 2) := by
  refine doppler_limit_of_jump_forward cubeWeight molassesBeamAxial
    (fun _ => Measure.dirac (1 : ℝ)) 1 1 1 1 (-1 / 2) 2 one_pos one_pos one_pos one_pos
    (by norm_num) two_pos cube_sum cube_mean cube_second (fun _ => inferInstance)
    (fun _ => integrable_dirac (by simp)) ?_
  intro t
  simp only [integral_dirac]
  rw [molasses_generator_sq _ _ 1 1 2 1 cubeWeight molassesBeamAxial
    one_ne_zero one_ne_zero two_ne_zero cube_sum cube_mean cube_second,
    recoil_heating_rate_eq 1 1 _ cubeWeight molassesBeamAxial cube_sum cube_mean cube_second]
  have hβ : dopplerFriction 1 1 1 1 (-1 / 2) = 1 := by norm_num [dopplerFriction]
  rw [hβ]
  norm_num [beamScatteringRate]
  exact hasDerivAt_const t 1

end CoelestisTest.AMOPhysics.DopplerBlochJump
