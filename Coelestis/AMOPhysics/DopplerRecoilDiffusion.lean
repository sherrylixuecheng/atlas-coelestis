import Coelestis.AMOPhysics.DopplerCooling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination

/-!
# AM-14 · Doppler limit from recoil diffusion and friction relaxation

**Theory.** AM-14.3 obtains the Doppler thermal energy from two inputs: the axial momentum
diffusion coefficient `D = (ℏk)² Γ s / (1 + (2δ/Γ)²)` (`hDiffusion`) and the balance `D = β E`
(`hBalance`). This module derives both from more primitive physics of standard three-axis
molasses.

**Setting.** A two-level atom (linewidth `Γ`, wave number `k`) at rest in six beams along
`±x, ±y, ±z`, each with saturation parameter `s` and detuning `δ`. In the weak-saturation model
each beam scatters photons at the Lorentzian rate `R = (Γ s / 2) / (1 + (2δ/Γ)²)`, the same rate
whose Doppler-shifted difference is the AM-14.1 force. Each scattering event gives an absorption
kick `ℏk` along its beam and an emission kick `ℏk n̂` in a random direction `n̂`.

**Assumptions (explicit hypotheses).**
* Emission: a finite probability law `w` on emission outcomes whose axial components `u` satisfy
  `∑ w = 1`, `∑ w u = 0` (no preferred sense) and `∑ w u² = 1/3` (the isotropic second moment).
  Isotropic emission, and the six cube directions with equal weights, both have these moments.
* Moment equation: the axial second moment `m(t) = ⟨p_z²⟩` obeys
  `m' = −(2β/M) m + H`, where `−β p/M` is the linear friction force of AM-14.1 and `H` is the
  recoil heating rate of an atom at rest (velocity dependence of the rates neglected). This is
  the second-moment equation of the linear Fokker–Planck (Ornstein–Uhlenbeck) model and is still
  an input; the stochastic process itself is not constructed.
* `k_B T = ⟨p_z²⟩/M` (equipartition per axis) defines the thermal energy.

**What is derived.**
* `dopplerForce_eq_rate_difference`: the AM-14.1 force is `ℏk (R(δ − kv) − R(δ + kv))`.
* `recoil_heating_rate_eq`: the recoil heating rate is `4 R (ℏk)²`: absorption from the two axial
  beams gives `2 R (ℏk)²`, emission after all six gives `6 R (ℏk)²/3`, cross terms vanish.
* `recoil_diffusion_eq`: hence `D = H/2 = (ℏk)² Γ s / (1 + (2δ/Γ)²)`, the former `hDiffusion`.
* `doppler_moment_relaxation`: every solution of the moment equation is
  `m(t) = HM/(2β) + (m(0) − HM/(2β)) e^{−2βt/M}`, so `m/M → H/(2β) = D/β`, the former
  `hBalance`, reached from any initial state.
* `doppler_thermal_energy_of_recoil_relaxation`: at red detuning, `⟨p_z²⟩/M` tends to the AM-14.3
  thermal energy, which is at least `ℏΓ/2` (AM-14.4).

**Version.** Weak saturation, two-level atom, symmetric six-beam molasses, rates evaluated at
rest, one axis. Sub-Doppler mechanisms are outside the two-level model (see the AM-14 note's
experimental counterexample).

**Proof sketch.** Expand the squared kick and use the three emission moments; sum the six
beams. For the moment equation, `(m − m∞) e^{2βt/M}` has zero derivative, hence is constant.

**Not covered.** The stochastic (compound-Poisson or Fokker–Planck) dynamics behind the moment
equation, velocity-dependent rates beyond linear order, finite-saturation corrections,
stimulated-emission (dipole-force) diffusion, and sub-Doppler cooling.

Catalogue id: AM-14 (proposed AM-14.5–AM-14.9). Statement and proof written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.AMOPhysics

/-- Weak-saturation photon scattering rate of one beam at (Doppler-shifted) detuning `Δ`. -/
noncomputable def beamScatteringRate (Γ s Δ : ℝ) : ℝ :=
  (Γ * s / 2) * (1 + (2 * Δ / Γ)^2)⁻¹

/-- Axial components, in units of `ℏk`, of the six molasses beams `+z, −z, +x, −x, +y, −y`. -/
def molassesBeamAxial : Fin 6 → ℝ := ![1, -1, 0, 0, 0, 0]

/-- Rate of increase of `⟨p_z²⟩` from the recoils of an atom at rest: each of the six beams
scatters at rate `R`, and an event gives the absorption kick `ℏk · molassesBeamAxial b` plus an
emission kick `ℏk · u j` with probability `w j`. -/
noncomputable def recoilHeatingRate {ι : Type*} [Fintype ι] (ℏ k R : ℝ) (w u : ι → ℝ) : ℝ :=
  ∑ b : Fin 6, R * ∑ j, w j * (ℏ * k * molassesBeamAxial b + ℏ * k * u j) ^ 2

/-- The AM-14.1 force is `ℏk` times the difference of the two beams' Doppler-shifted
scattering rates. -/
theorem dopplerForce_eq_rate_difference (ℏ Γ k s δ v : ℝ) :
    dopplerForce ℏ Γ k s δ v =
      ℏ * k * (beamScatteringRate Γ s (δ - k * v) - beamScatteringRate Γ s (δ + k * v)) := by
  unfold dopplerForce beamScatteringRate
  ring

/-- **Recoil heating rate.** If the emission law has total weight `1`, zero mean axial
component and axial second moment `1/3`, the recoil heating rate of the six-beam molasses is
`4 R (ℏk)²`. -/
theorem recoil_heating_rate_eq {ι : Type*} [Fintype ι] (ℏ k R : ℝ) (w u : ι → ℝ)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0) (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3) :
    recoilHeatingRate ℏ k R w u = 4 * R * (ℏ * k) ^ 2 := by
  have hInner : ∀ a : ℝ, ∑ j, w j * (ℏ * k * a + ℏ * k * u j) ^ 2 =
      (ℏ * k) ^ 2 * (a ^ 2 * ∑ j, w j + 2 * a * ∑ j, w j * u j + ∑ j, w j * u j ^ 2) := by
    intro a
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold recoilHeatingRate
  simp only [hInner, hSum, hMean, hSecond]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, molassesBeamAxial, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  ring

/-- **Recoil diffusion coefficient.** With every beam scattering at the weak-saturation rate,
half the recoil heating rate is `(ℏk)² Γ s / (1 + (2δ/Γ)²)`, the diffusion coefficient that
AM-14.3 assumes. -/
theorem recoil_diffusion_eq {ι : Type*} [Fintype ι] (ℏ Γ k s δ : ℝ) (w u : ι → ℝ)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0) (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3) :
    recoilHeatingRate ℏ k (beamScatteringRate Γ s δ) w u / 2 =
      (ℏ * k) ^ 2 * Γ * s / (1 + (2 * δ / Γ) ^ 2) := by
  rw [recoil_heating_rate_eq ℏ k _ w u hSum hMean hSecond]
  unfold beamScatteringRate
  ring

/-- **Relaxation of the second moment.** If `m' = −(2β/M) m + H` with `M, β > 0`, then
`m(t) = HM/(2β) + (m(0) − HM/(2β)) e^{−(2β/M) t}` for all `t`, and `m(t)/M → H/(2β)`. -/
theorem doppler_moment_relaxation (m : ℝ → ℝ) (M β H : ℝ) (hMass : 0 < M) (hFriction : 0 < β)
    (hMoment : ∀ t, HasDerivAt m (-(2 * β / M) * m t + H) t) :
    (∀ t, m t = H * M / (2 * β) + (m 0 - H * M / (2 * β)) * Real.exp (-(2 * β / M * t))) ∧
      Tendsto (fun t => m t / M) atTop (𝓝 (H / (2 * β))) := by
  have hKey : 2 * β / M * (H * M / (2 * β)) = H := by
    rw [div_mul_div_comm, div_eq_iff (by positivity)]
    ring
  have hDeriv : ∀ t, HasDerivAt (fun y => (m y - H * M / (2 * β)) * Real.exp (2 * β / M * y))
      0 t := by
    intro t
    have hExp : HasDerivAt (fun y => Real.exp (2 * β / M * y))
        (Real.exp (2 * β / M * t) * (2 * β / M * 1)) t :=
      ((hasDerivAt_id' t).const_mul (2 * β / M)).exp
    refine (((hMoment t).sub_const (H * M / (2 * β))).mul hExp).congr_deriv ?_
    linear_combination (-Real.exp (2 * β / M * t)) * hKey
  have hConst : ∀ t, (m t - H * M / (2 * β)) * Real.exp (2 * β / M * t) =
      m 0 - H * M / (2 * β) := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun y => (hDeriv y).differentiableAt)
      (fun y => (hDeriv y).deriv) t 0
    simpa only [mul_zero, Real.exp_zero, mul_one] using h
  have hSol : ∀ t,
      m t = H * M / (2 * β) + (m 0 - H * M / (2 * β)) * Real.exp (-(2 * β / M * t)) := by
    intro t
    have hInv : Real.exp (2 * β / M * t) * Real.exp (-(2 * β / M * t)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (Real.exp (-(2 * β / M * t))) * hConst t -
      (m t - H * M / (2 * β)) * hInv
  refine ⟨hSol, ?_⟩
  have hRate : 0 < 2 * β / M := by positivity
  have hExpLim : Tendsto (fun t => Real.exp (-(2 * β / M * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  have hLim := ((hExpLim.const_mul (m 0 - H * M / (2 * β))).const_add
    (H * M / (2 * β))).div_const M
  have hVal : (H * M / (2 * β) + (m 0 - H * M / (2 * β)) * 0) / M = H / (2 * β) := by
    rw [mul_zero, add_zero, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hVal] at hLim
  exact hLim.congr fun t => by rw [hSol t]

/-- **Doppler limit from recoil diffusion and friction relaxation.** At red detuning, if the
emission law has the isotropic moments and the axial second moment of an atom of mass `M`
obeys `m' = −(2β/M) m + H` with `β` the AM-14.1 friction coefficient and `H` the six-beam
recoil heating rate at the weak-saturation scattering rate, then `m(t)/M` tends to the AM-14.3
thermal energy, which is at least `ℏΓ/2`. Neither the diffusion coefficient nor the
friction–diffusion balance is assumed. -/
theorem doppler_thermal_energy_of_recoil_relaxation {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (m : ℝ → ℝ) (ℏ Γ k s δ M : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0) (hMass : 0 < M)
    (hSum : ∑ j, w j = 1) (hMean : ∑ j, w j * u j = 0) (hSecond : ∑ j, w j * u j ^ 2 = 1 / 3)
    (hMoment : ∀ t, HasDerivAt m
      (-(2 * dopplerFriction ℏ Γ k s δ / M) * m t +
        recoilHeatingRate ℏ k (beamScatteringRate Γ s δ) w u) t) :
    Tendsto (fun t => m t / M) atTop (𝓝 (dopplerThermalEnergy ℏ Γ δ)) ∧
      ℏ * Γ / 2 ≤ dopplerThermalEnergy ℏ Γ δ := by
  have hβ := (doppler_friction_pos_iff ℏ Γ k s δ hPlanck hLinewidth hWave hIntensity).2 hRed
  obtain ⟨-, hLim⟩ := doppler_moment_relaxation m M (dopplerFriction ℏ Γ k s δ)
    (recoilHeatingRate ℏ k (beamScatteringRate Γ s δ) w u) hMass hβ hMoment
  have hE : recoilHeatingRate ℏ k (beamScatteringRate Γ s δ) w u /
      (2 * dopplerFriction ℏ Γ k s δ) = dopplerThermalEnergy ℏ Γ δ := by
    refine doppler_thermal_energy_of_balance ℏ Γ k s δ
      (recoilHeatingRate ℏ k (beamScatteringRate Γ s δ) w u / 2)
      (recoilHeatingRate ℏ k (beamScatteringRate Γ s δ) w u /
        (2 * dopplerFriction ℏ Γ k s δ)) hPlanck hLinewidth hWave
      hIntensity hRed (recoil_diffusion_eq ℏ Γ k s δ w u hSum hMean hSecond) ?_
    rw [eq_comm, mul_div_assoc', div_eq_iff (mul_ne_zero two_ne_zero hβ.ne')]
    ring
  refine ⟨?_, (doppler_temperature_minimum ℏ Γ δ hPlanck hLinewidth hRed).1⟩
  rw [← hE]
  exact hLim

end Coelestis.AMOPhysics
