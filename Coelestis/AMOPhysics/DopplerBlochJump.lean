import Coelestis.AMOPhysics.DopplerRecoilDiffusion
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# AM-14 · Doppler cooling from the optical Bloch steady state and a recoil jump generator

**Theory.** `DopplerRecoilDiffusion` derives the AM-14 Doppler limit from two remaining inputs:
the weak-saturation Lorentzian scattering rate `beamScatteringRate` of each beam, and the
second-moment equation `m' = −(2β/M) m + H` (`hMoment`). This module derives
* the scattering rate from the steady state of the two-level optical Bloch equations, in the
  weak-saturation limit, with an exact error formula; and
* the moment equation from the forward (Dynkin) equation of the recoil jump process for the test
  function `p²`, whose generator is computed here.

**Setting.** A two-level atom with linewidth `Γ > 0`, Rabi frequency `Ω` and detuning `Δ`; Bloch
vector `(u, v, w)` with `w = ρ_ee − ρ_gg`, evolving under
`u' = Δ v − (Γ/2) u`, `v' = −Δ u + Ω w − (Γ/2) v`, `w' = −Ω v − Γ (w + 1)` (rotating frame,
rotating-wave approximation, purely radiative damping). The scattering rate is `Γ ρ_ee` with
`ρ_ee = (1 + w)/2`, and `s = 2Ω²/Γ²` is the on-resonance saturation parameter.
In the molasses, six beams along `±x, ±y, ±z` scatter independently. An atom of axial momentum
`p` (mass `M`) undergoes jumps `p ↦ p + ℏk (a_b + u_j)` at rate `R_b(p)` times the emission weight
`w_j`, where `a_b` is the axial component of beam `b`.

**Assumptions (explicit hypotheses).**
* The optical Bloch equations above (their stationary point is computed, not assumed).
* Independent beams: the two-beam force is the difference of single-beam rates (no interference
  or saturation cross terms between beams).
* The Doppler-shifted rates are replaced by their first-order Taylor polynomial in `p`
  (`linearizedBeamRate`); `molasses_rate_hasDerivAt_plus/minus` prove that this polynomial is the
  first-order expansion of the weak-saturation rate.
* The law `μ t` of the axial momentum consists of probability measures with integrable `p²`,
  and `t ↦ ∫ p² dμ_t` has derivative `∫ (L p²) dμ_t`, where `L` is the jump generator (the forward
  equation of the jump process tested against `p²`). The process itself is not constructed.
* Emission moments `∑ w = 1`, `∑ w u = 0`, `∑ w u² = 1/3`, as in `DopplerRecoilDiffusion`.

**What is derived.**
* `optical_bloch_steady_excited`: every stationary Bloch vector has
  `ρ_ee = (Ω²/4)/(Δ² + Ω²/2 + Γ²/4)`; `optical_bloch_steady_exists` gives one.
* `optical_bloch_scattering_rate`: `Γ ρ_ee = (Γ s/2)/(1 + s + (2Δ/Γ)²)` with `s = 2Ω²/Γ²`.
* `bloch_rate_weak_saturation`: this rate has derivative `beamScatteringRate Γ 1 Δ` at `s = 0`,
  and `beamScatteringRate − blochScatteringRate = beamScatteringRate · s/(1 + s + (2Δ/Γ)²)`.
* `bloch_force_weak_saturation`: the AM-14.1 force is the first-order term in `s` of the
  two-beam Bloch force.
* `molasses_generator_sq`: with the linearized rates the generator maps `p²` to
  `−(2β/M) p² + H`, with `H` the recoil heating rate of `DopplerRecoilDiffusion`.
* `doppler_limit_of_jump_forward`: under the forward equation, `⟨p²⟩/M` tends to the AM-14.3
  thermal energy, which is at least `ℏΓ/2`. `hMoment` is no longer assumed.

**Version.** Weak saturation, two-level atom, independent beams, linearized Doppler rates, one
axis. Sub-Doppler cooling is outside the two-level model (see the AM-14 note's counterexample).

**Proof sketch.** Eliminate `u` and `v` from the stationary equations by a linear combination.
For the generator, expand `(p + c)² − p²`, use the emission moments, and sum the six beams.
For the moments, integrate the generator identity against a probability measure.

**Not covered.** Construction of the jump process and proof of its forward equation; velocity
dependence of the rates beyond first order; saturation cross terms between beams; dipole-force
diffusion; the transient approach of the internal state to its stationary point.

Catalogue id: AM-14 (proposals in `catalog-draft.toml`). Statement and proof written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Coelestis.AMOPhysics

/-- Right-hand side of the two-level optical Bloch equations for the Bloch vector `(u, v, w)`,
`w = ρ_ee − ρ_gg`, with linewidth `Γ`, Rabi frequency `Ω` and detuning `Δ`. -/
noncomputable def opticalBlochRHS (Γ Ω Δ : ℝ) (b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Δ * b 1 - Γ / 2 * b 0, -Δ * b 0 + Ω * b 2 - Γ / 2 * b 1, -Ω * b 1 - Γ * (b 2 + 1)]

/-- Exact steady-state scattering rate `Γ ρ_ee` of one beam with saturation parameter `s`. -/
noncomputable def blochScatteringRate (Γ s Δ : ℝ) : ℝ :=
  (Γ * s / 2) / (1 + s + (2 * Δ / Γ) ^ 2)

/-- **Optical Bloch steady state.** Every stationary Bloch vector has excited population
`ρ_ee = (Ω²/4)/(Δ² + Ω²/2 + Γ²/4)`. -/
theorem optical_bloch_steady_excited (Γ Ω Δ : ℝ) (b : Fin 3 → ℝ) (hLinewidth : 0 < Γ)
    (hSteady : opticalBlochRHS Γ Ω Δ b = 0) :
    (1 + b 2) / 2 = (Ω ^ 2 / 4) / (Δ ^ 2 + Ω ^ 2 / 2 + Γ ^ 2 / 4) := by
  have e0 : Δ * b 1 - Γ / 2 * b 0 = 0 := by simpa [opticalBlochRHS] using congrFun hSteady 0
  have e1 : -Δ * b 0 + Ω * b 2 - Γ / 2 * b 1 = 0 := by
    simpa [opticalBlochRHS] using congrFun hSteady 1
  have e2 : -Ω * b 1 - Γ * (b 2 + 1) = 0 := by simpa [opticalBlochRHS] using congrFun hSteady 2
  have hKey : Γ * ((1 + b 2) * (Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2) - 2 * Ω ^ 2) = 0 := by
    linear_combination (-(Γ ^ 2 + 4 * Δ ^ 2)) * e2 + (2 * Γ * Ω) * e1 - (4 * Δ * Ω) * e0
  have hCore := (mul_eq_zero.mp hKey).resolve_left hLinewidth.ne'
  have hDen : 0 < Δ ^ 2 + Ω ^ 2 / 2 + Γ ^ 2 / 4 := by positivity
  rw [eq_div_iff hDen.ne']
  linear_combination hCore / 8

/-- A stationary Bloch vector exists. -/
theorem optical_bloch_steady_exists (Γ Ω Δ : ℝ) (hLinewidth : 0 < Γ) :
    ∃ b : Fin 3 → ℝ, opticalBlochRHS Γ Ω Δ b = 0 := by
  have hD : 0 < Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2 := by positivity
  set D := Γ ^ 2 + 4 * Δ ^ 2 + 2 * Ω ^ 2
  refine ⟨![-4 * Δ * Ω / D, -2 * Γ * Ω / D, -(Γ ^ 2 + 4 * Δ ^ 2) / D], ?_⟩
  ext i
  fin_cases i <;>
    simp [opticalBlochRHS] <;> field_simp <;> ring

/-- **Scattering rate from the Bloch steady state.** With `s = 2Ω²/Γ²`, the stationary
scattering rate `Γ ρ_ee` is `(Γ s/2)/(1 + s + (2Δ/Γ)²)`. -/
theorem optical_bloch_scattering_rate (Γ Ω Δ : ℝ) (b : Fin 3 → ℝ) (hLinewidth : 0 < Γ)
    (hSteady : opticalBlochRHS Γ Ω Δ b = 0) :
    Γ * ((1 + b 2) / 2) = blochScatteringRate Γ (2 * Ω ^ 2 / Γ ^ 2) Δ := by
  rw [optical_bloch_steady_excited Γ Ω Δ b hLinewidth hSteady, blochScatteringRate]
  have hDen : 0 < Δ ^ 2 + Ω ^ 2 / 2 + Γ ^ 2 / 4 := by positivity
  have hDen' : 0 < 1 + 2 * Ω ^ 2 / Γ ^ 2 + (2 * Δ / Γ) ^ 2 := by positivity
  field_simp
  ring

/-- **Weak-saturation limit.** The Bloch scattering rate has derivative
`beamScatteringRate Γ 1 Δ` at `s = 0`, the weak-saturation rate is linear in `s`, and its excess
over the Bloch rate is exactly `beamScatteringRate · s/(1 + s + (2Δ/Γ)²)`. -/
theorem bloch_rate_weak_saturation (Γ s Δ : ℝ) (hLinewidth : 0 < Γ) (hIntensity : 0 ≤ s) :
    HasDerivAt (fun s' => blochScatteringRate Γ s' Δ) (beamScatteringRate Γ 1 Δ) 0 ∧
      beamScatteringRate Γ s Δ = s * beamScatteringRate Γ 1 Δ ∧
      beamScatteringRate Γ s Δ - blochScatteringRate Γ s Δ =
        beamScatteringRate Γ s Δ * (s / (1 + s + (2 * Δ / Γ) ^ 2)) := by
  have hDen0 : (1 + 0 + (2 * Δ / Γ) ^ 2 : ℝ) ≠ 0 := by positivity
  have hDen : (1 + s + (2 * Δ / Γ) ^ 2 : ℝ) ≠ 0 := by positivity
  have hDen1 : (1 + (2 * Δ / Γ) ^ 2 : ℝ) ≠ 0 := by positivity
  refine ⟨?_, by unfold beamScatteringRate; ring, ?_⟩
  · have hNum : HasDerivAt (fun s' : ℝ => Γ * s' / 2) (Γ * 1 / 2) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul Γ).div_const 2
    have hDenD : HasDerivAt (fun s' : ℝ => 1 + s' + (2 * Δ / Γ) ^ 2) 1 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).add_const ((2 * Δ / Γ) ^ 2)
    refine (hNum.div hDenD hDen0).congr_deriv ?_
    unfold beamScatteringRate
    field_simp
    ring
  · unfold beamScatteringRate blochScatteringRate
    field_simp
    ring

/-- Two-beam axial force with each beam scattering at its exact Bloch rate. -/
noncomputable def blochForce (ℏ Γ k s δ v : ℝ) : ℝ :=
  ℏ * k * (blochScatteringRate Γ s (δ - k * v) - blochScatteringRate Γ s (δ + k * v))

/-- **AM-14.1 force as the weak-saturation limit.** The weak-saturation force is `s` times the
derivative at `s = 0` of the two-beam Bloch force. -/
theorem bloch_force_weak_saturation (ℏ Γ k s δ v : ℝ) (hLinewidth : 0 < Γ) :
    HasDerivAt (fun s' => blochForce ℏ Γ k s' δ v) (dopplerForce ℏ Γ k 1 δ v) 0 ∧
      dopplerForce ℏ Γ k s δ v = s * dopplerForce ℏ Γ k 1 δ v := by
  refine ⟨?_, by unfold dopplerForce; ring⟩
  have hMinus := (bloch_rate_weak_saturation Γ 0 (δ - k * v) hLinewidth le_rfl).1
  have hPlus := (bloch_rate_weak_saturation Γ 0 (δ + k * v) hLinewidth le_rfl).1
  refine ((hMinus.sub hPlus).const_mul (ℏ * k)).congr_deriv ?_
  rw [dopplerForce_eq_rate_difference]

/-- The `+z` beam's weak-saturation rate at axial velocity `v` has derivative `−β/(2ℏk)` at
`v = 0`. -/
theorem molasses_rate_hasDerivAt_plus (ℏ Γ k s δ : ℝ) (hPlanck : ℏ ≠ 0) (hLinewidth : 0 < Γ)
    (hWave : k ≠ 0) :
    HasDerivAt (fun v => beamScatteringRate Γ s (δ - k * v))
      (-(dopplerFriction ℏ Γ k s δ / (2 * (ℏ * k)))) 0 := by
  have hShift : HasDerivAt (fun v => δ - k * v) (-k) 0 := by
    simpa only [mul_one] using HasDerivAt.const_sub δ ((hasDerivAt_id' (0 : ℝ)).const_mul k)
  have hDen := (((hShift.const_mul 2).div_const Γ).pow 2).const_add 1
  have hDenom : (1 + (2 * δ / Γ) ^ 2 : ℝ) ≠ 0 := by positivity
  have hInv := HasDerivAt.inv hDen (by simpa using hDenom)
  unfold beamScatteringRate
  refine (hInv.const_mul (Γ * s / 2)).congr_deriv ?_
  simp [dopplerFriction]
  field_simp
  ring

/-- The `−z` beam's weak-saturation rate at axial velocity `v` has derivative `β/(2ℏk)` at
`v = 0`. -/
theorem molasses_rate_hasDerivAt_minus (ℏ Γ k s δ : ℝ) (hPlanck : ℏ ≠ 0) (hLinewidth : 0 < Γ)
    (hWave : k ≠ 0) :
    HasDerivAt (fun v => beamScatteringRate Γ s (δ + k * v))
      (dopplerFriction ℏ Γ k s δ / (2 * (ℏ * k))) 0 := by
  have hShift : HasDerivAt (fun v => δ + k * v) k 0 := by
    simpa only [mul_one] using HasDerivAt.const_add δ ((hasDerivAt_id' (0 : ℝ)).const_mul k)
  have hDen := (((hShift.const_mul 2).div_const Γ).pow 2).const_add 1
  have hDenom : (1 + (2 * δ / Γ) ^ 2 : ℝ) ≠ 0 := by positivity
  have hInv := HasDerivAt.inv hDen (by simpa using hDenom)
  unfold beamScatteringRate
  refine (hInv.const_mul (Γ * s / 2)).congr_deriv ?_
  simp [dopplerFriction]
  field_simp
  ring

/-- First-order (in velocity `p/M`) scattering rate of molasses beam `b` for an atom of axial
momentum `p`: `R − a_b (β/(2ℏk)) (p/M)`, with `a_b` the beam's axial component. -/
noncomputable def linearizedBeamRate (R β ℏ k M p : ℝ) (b : Fin 6) : ℝ :=
  R - molassesBeamAxial b * (β / (2 * (ℏ * k))) * (p / M)

/-- Generator of the axial recoil jump process: beam `b` scatters at rate `rate p b`, and an event
moves `p` to `p + ℏk (a_b + u_j)` with probability `w j`. -/
noncomputable def molassesJumpGenerator {ι : Type*} [Fintype ι] (rate : ℝ → Fin 6 → ℝ)
    (ℏ k : ℝ) (w u : ι → ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ b : Fin 6, rate p b *
    ∑ j, w j * (f (p + (ℏ * k * molassesBeamAxial b + ℏ * k * u j)) - f p)

/-- **Generator on `p²`.** With linearized rates and the isotropic emission moments, the jump
generator maps `p²` to `−(2β/M) p² + H`, where `H` is the six-beam recoil heating rate at rest. -/
theorem molasses_generator_sq {ι : Type*} [Fintype ι] (R β ℏ k M p : ℝ) (w u : ι → ℝ)
    (hPlanck : ℏ ≠ 0) (hWave : k ≠ 0) (hMass : M ≠ 0)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0) (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3) :
    molassesJumpGenerator (linearizedBeamRate R β ℏ k M) ℏ k w u (fun q => q ^ 2) p =
      -(2 * β / M) * p ^ 2 + recoilHeatingRate ℏ k R w u := by
  have hInner : ∀ a : ℝ, ∑ j, w j * ((p + (ℏ * k * a + ℏ * k * u j)) ^ 2 - p ^ 2) =
      2 * p * (ℏ * k) * (a * ∑ j, w j + ∑ j, w j * u j) +
        (ℏ * k) ^ 2 * (a ^ 2 * ∑ j, w j + 2 * a * ∑ j, w j * u j + ∑ j, w j * u j ^ 2) := by
    intro a
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [recoil_heating_rate_eq ℏ k R w u hSum hMean hSecond]
  unfold molassesJumpGenerator
  simp only [hInner, hSum, hMean, hSecond]
  simp only [linearizedBeamRate, Fin.sum_univ_succ, Fin.sum_univ_zero, molassesBeamAxial,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  field_simp
  ring

/-- **Doppler limit from the jump-process forward equation.** At red detuning, let `μ t` be
probability laws of the axial momentum with integrable `p²`, whose second moment obeys the
forward equation of the recoil jump process with weak-saturation rates linearized in velocity
and isotropic emission moments. Then `⟨p²⟩/M` tends to the AM-14.3 thermal energy, which is at
least `ℏΓ/2`. -/
theorem doppler_limit_of_jump_forward {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (μ : ℝ → Measure ℝ) (ℏ Γ k s δ M : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0) (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3)
    (hProb : ∀ t, IsProbabilityMeasure (μ t))
    (hIntegrable : ∀ t, Integrable (fun p : ℝ => p ^ 2) (μ t))
    (hForward : ∀ t, HasDerivAt (fun t' => ∫ p, p ^ 2 ∂μ t')
      (∫ p, molassesJumpGenerator
        (linearizedBeamRate (beamScatteringRate Γ s δ) (dopplerFriction ℏ Γ k s δ) ℏ k M)
        ℏ k w u (fun q => q ^ 2) p ∂μ t) t) :
    Tendsto (fun t => (∫ p, p ^ 2 ∂μ t) / M) atTop (𝓝 (dopplerThermalEnergy ℏ Γ δ)) ∧
      ℏ * Γ / 2 ≤ dopplerThermalEnergy ℏ Γ δ := by
  refine doppler_thermal_energy_of_recoil_relaxation w u (fun t => ∫ p, p ^ 2 ∂μ t)
    ℏ Γ k s δ M hPlanck hLinewidth hWave hIntensity hRed hMass hSum hMean hSecond ?_
  intro t
  have := hProb t
  refine (hForward t).congr_deriv ?_
  simp_rw [molasses_generator_sq _ _ ℏ k M _ w u hPlanck.ne' hWave.ne' hMass.ne' hSum hMean
    hSecond]
  rw [integral_add ((hIntegrable t).const_mul _) (integrable_const _), integral_const_mul]
  simp

end Coelestis.AMOPhysics
