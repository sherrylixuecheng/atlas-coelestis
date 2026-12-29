import CoelestisStatements.AMOPhysics.DopplerRecoilDiffusion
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

Catalogue id: AM-14 (proposals in `catalog-draft.toml`). Statement written by Claude Opus 5.5 medium.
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
  sorry

/-- A stationary Bloch vector exists. -/
theorem optical_bloch_steady_exists (Γ Ω Δ : ℝ) (hLinewidth : 0 < Γ) :
    ∃ b : Fin 3 → ℝ, opticalBlochRHS Γ Ω Δ b = 0 := by
  sorry

/-- **Scattering rate from the Bloch steady state.** With `s = 2Ω²/Γ²`, the stationary
scattering rate `Γ ρ_ee` is `(Γ s/2)/(1 + s + (2Δ/Γ)²)`. -/
theorem optical_bloch_scattering_rate (Γ Ω Δ : ℝ) (b : Fin 3 → ℝ) (hLinewidth : 0 < Γ)
    (hSteady : opticalBlochRHS Γ Ω Δ b = 0) :
    Γ * ((1 + b 2) / 2) = blochScatteringRate Γ (2 * Ω ^ 2 / Γ ^ 2) Δ := by
  sorry

/-- **Weak-saturation limit.** The Bloch scattering rate has derivative
`beamScatteringRate Γ 1 Δ` at `s = 0`, the weak-saturation rate is linear in `s`, and its excess
over the Bloch rate is exactly `beamScatteringRate · s/(1 + s + (2Δ/Γ)²)`. -/
theorem bloch_rate_weak_saturation (Γ s Δ : ℝ) (hLinewidth : 0 < Γ) (hIntensity : 0 ≤ s) :
    HasDerivAt (fun s' => blochScatteringRate Γ s' Δ) (beamScatteringRate Γ 1 Δ) 0 ∧
      beamScatteringRate Γ s Δ = s * beamScatteringRate Γ 1 Δ ∧
      beamScatteringRate Γ s Δ - blochScatteringRate Γ s Δ =
        beamScatteringRate Γ s Δ * (s / (1 + s + (2 * Δ / Γ) ^ 2)) := by
  sorry

/-- Two-beam axial force with each beam scattering at its exact Bloch rate. -/
noncomputable def blochForce (ℏ Γ k s δ v : ℝ) : ℝ :=
  ℏ * k * (blochScatteringRate Γ s (δ - k * v) - blochScatteringRate Γ s (δ + k * v))

/-- **AM-14.1 force as the weak-saturation limit.** The weak-saturation force is `s` times the
derivative at `s = 0` of the two-beam Bloch force. -/
theorem bloch_force_weak_saturation (ℏ Γ k s δ v : ℝ) (hLinewidth : 0 < Γ) :
    HasDerivAt (fun s' => blochForce ℏ Γ k s' δ v) (dopplerForce ℏ Γ k 1 δ v) 0 ∧
      dopplerForce ℏ Γ k s δ v = s * dopplerForce ℏ Γ k 1 δ v := by
  sorry

/-- The `+z` beam's weak-saturation rate at axial velocity `v` has derivative `−β/(2ℏk)` at
`v = 0`. -/
theorem molasses_rate_hasDerivAt_plus (ℏ Γ k s δ : ℝ) (hPlanck : ℏ ≠ 0) (hLinewidth : 0 < Γ)
    (hWave : k ≠ 0) :
    HasDerivAt (fun v => beamScatteringRate Γ s (δ - k * v))
      (-(dopplerFriction ℏ Γ k s δ / (2 * (ℏ * k)))) 0 := by
  sorry

/-- The `−z` beam's weak-saturation rate at axial velocity `v` has derivative `β/(2ℏk)` at
`v = 0`. -/
theorem molasses_rate_hasDerivAt_minus (ℏ Γ k s δ : ℝ) (hPlanck : ℏ ≠ 0) (hLinewidth : 0 < Γ)
    (hWave : k ≠ 0) :
    HasDerivAt (fun v => beamScatteringRate Γ s (δ + k * v))
      (dopplerFriction ℏ Γ k s δ / (2 * (ℏ * k))) 0 := by
  sorry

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
  sorry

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
  sorry

end Coelestis.AMOPhysics
