import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# AM-14 · Weak-saturation Doppler cooling

Two equally intense counterpropagating beams act on a two-level atom. Take the axial force to be
the difference of their Doppler-shifted Lorentzian scattering forces in the weak-saturation model.
Here `δ = ω_laser − ω_atom`, `Γ` is the natural linewidth, `k` is the wave-number magnitude,
`ℏ` is the reduced Planck constant, and `s` is the on-resonance saturation parameter per beam.
The result is the linearization at zero axial velocity.

The thermal result assumes an axial momentum diffusion coefficient
`D = (ℏ k)² Γ s / (1 + (2 δ / Γ)²)` and the equilibrium balance `D = β E`, where
`E = k_B T` is the thermal energy and `β` is the axial friction coefficient.
This diffusion model applies in standard symmetric three-axis molasses and is a separate input
from the axial two-beam force. The low-intensity temperature and damping agree with the
weak-saturation forms of Chang et al., Phys. Rev. A 90, 063407 (2014), Sec. II A,
<https://arxiv.org/html/1409.2519#S2.SS1>. The statements do not derive the recoil geometry,
the temperature balance, finite-saturation corrections, or sub-Doppler cooling.
-/

namespace Coelestis.AMOPhysics

/-- Net axial scattering force of two equal, counterpropagating beams in the weak-saturation
Lorentzian model. -/
noncomputable def dopplerForce (ℏ Γ k s δ v : ℝ) : ℝ :=
  (ℏ * k * Γ * s / 2) *
    ((1 + (2 * (δ - k * v) / Γ)^2)⁻¹ - (1 + (2 * (δ + k * v) / Γ)^2)⁻¹)

/-- Friction coefficient appearing in the first-order force `−β v`. -/
noncomputable def dopplerFriction (ℏ Γ k s δ : ℝ) : ℝ :=
  (8 * ℏ * k^2 * s / (Γ * (1 + (2 * δ / Γ)^2)^2)) * (-δ)

/-- The weak-saturation thermal energy `k_B T` at red detuning. -/
noncomputable def dopplerThermalEnergy (ℏ Γ δ : ℝ) : ℝ :=
  (ℏ * Γ / 4) * ((1 + (2 * δ / Γ)^2) / (2 * |δ| / Γ))

/-- The net force vanishes at rest, and its linear term is the negative of the friction
coefficient times velocity. -/
theorem doppler_force_linearization (ℏ Γ k s δ : ℝ) (hLinewidth : 0 < Γ) :
    dopplerForce ℏ Γ k s δ 0 = 0 ∧
      HasDerivAt (dopplerForce ℏ Γ k s δ) (-dopplerFriction ℏ Γ k s δ) 0 := by
  sorry

/-- With positive linewidth, reduced Planck constant, wave number, and beam intensity, the
linearized force damps the motion precisely at red detuning. -/
theorem doppler_friction_pos_iff (ℏ Γ k s δ : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s) :
    0 < dopplerFriction ℏ Γ k s δ ↔ δ < 0 := by
  sorry

/-- At red detuning, the specified recoil diffusion and friction–diffusion balance determine
the equilibrium thermal energy. -/
theorem doppler_thermal_energy_of_balance (ℏ Γ k s δ D E : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0)
    (hDiffusion : D = (ℏ * k)^2 * Γ * s / (1 + (2 * δ / Γ)^2))
    (hBalance : D = dopplerFriction ℏ Γ k s δ * E) :
    E = dopplerThermalEnergy ℏ Γ δ := by
  sorry

/-- The Doppler lower bound on the thermal energy is attained at exactly half a linewidth of
red detuning. -/
theorem doppler_temperature_minimum (ℏ Γ δ : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hRed : δ < 0) :
    ℏ * Γ / 2 ≤ dopplerThermalEnergy ℏ Γ δ ∧
      (dopplerThermalEnergy ℏ Γ δ = ℏ * Γ / 2 ↔ δ = -Γ / 2) := by
  sorry

end Coelestis.AMOPhysics
