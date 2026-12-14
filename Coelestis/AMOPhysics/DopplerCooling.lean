import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

For the proof, differentiate each shifted Lorentzian and subtract at zero. The expression for
the thermal energy follows by cancelling the friction prefactors. With `x = 2 |δ| / Γ > 0`,
the excess above the Doppler bound is `(ℏ Γ / 4) (x − 1)² / x`.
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
  constructor
  · simp [dopplerForce]
  have hShiftMinus : HasDerivAt (fun v => δ - k * v) (-k) 0 := by
    simpa only [mul_one] using HasDerivAt.const_sub δ ((hasDerivAt_id' (0 : ℝ)).const_mul k)
  have hShiftPlus : HasDerivAt (fun v => δ + k * v) k 0 := by
    simpa only [mul_one] using HasDerivAt.const_add δ ((hasDerivAt_id' (0 : ℝ)).const_mul k)
  have hDenMinus := (((hShiftMinus.const_mul 2).div_const Γ).pow 2).const_add 1
  have hDenPlus := (((hShiftPlus.const_mul 2).div_const Γ).pow 2).const_add 1
  have hDenom : (1 + (2 * δ / Γ)^2 : ℝ) ≠ 0 := by positivity
  have hInvMinus := HasDerivAt.inv hDenMinus (by simpa using hDenom)
  have hInvPlus := HasDerivAt.inv hDenPlus (by simpa using hDenom)
  unfold dopplerForce
  refine (HasDerivAt.const_mul _ (HasDerivAt.sub hInvMinus hInvPlus)).congr_deriv ?_
  simp [dopplerFriction]
  field_simp [hLinewidth.ne', hDenom]
  ring

/-- With positive linewidth, reduced Planck constant, wave number, and beam intensity, the
linearized force damps the motion precisely at red detuning. -/
theorem doppler_friction_pos_iff (ℏ Γ k s δ : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s) :
    0 < dopplerFriction ℏ Γ k s δ ↔ δ < 0 := by
  have hPrefactor : 0 < 8 * ℏ * k^2 * s / (Γ * (1 + (2 * δ / Γ)^2)^2) := by
    positivity
  change 0 < _ * -δ ↔ δ < 0
  rw [mul_pos_iff_of_pos_left hPrefactor, neg_pos]

/-- At red detuning, the specified recoil diffusion and friction–diffusion balance determine
the equilibrium thermal energy. -/
theorem doppler_thermal_energy_of_balance (ℏ Γ k s δ D E : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hWave : 0 < k) (hIntensity : 0 < s)
    (hRed : δ < 0)
    (hDiffusion : D = (ℏ * k)^2 * Γ * s / (1 + (2 * δ / Γ)^2))
    (hBalance : D = dopplerFriction ℏ Γ k s δ * E) :
    E = dopplerThermalEnergy ℏ Γ δ := by
  have hFriction := (doppler_friction_pos_iff ℏ Γ k s δ hPlanck hLinewidth hWave
    hIntensity).2 hRed
  apply mul_left_cancel₀ hFriction.ne'
  rw [← hBalance, hDiffusion, dopplerFriction, dopplerThermalEnergy, abs_of_neg hRed]
  have hDenom : (1 + (2 * δ / Γ)^2 : ℝ) ≠ 0 := by positivity
  field_simp [hLinewidth.ne', hRed.ne, hDenom]
  ring

/-- The Doppler lower bound on the thermal energy is attained at exactly half a linewidth of
red detuning. -/
theorem doppler_temperature_minimum (ℏ Γ δ : ℝ)
    (hPlanck : 0 < ℏ) (hLinewidth : 0 < Γ) (hRed : δ < 0) :
    ℏ * Γ / 2 ≤ dopplerThermalEnergy ℏ Γ δ ∧
      (dopplerThermalEnergy ℏ Γ δ = ℏ * Γ / 2 ↔ δ = -Γ / 2) := by
  let x := 2 * |δ| / Γ
  have hx : 0 < x := by
    dsimp [x]
    rw [abs_of_neg hRed]
    exact div_pos (mul_pos (by norm_num) (neg_pos.mpr hRed)) hLinewidth
  have hScale : 0 < ℏ * Γ / 4 := by positivity
  have hGap : dopplerThermalEnergy ℏ Γ δ - ℏ * Γ / 2 =
      (ℏ * Γ / 4) * ((x - 1)^2 / x) := by
    have hSquare : x^2 = (2 * δ / Γ)^2 := by
      dsimp [x]
      rw [abs_of_neg hRed]
      ring
    change (ℏ * Γ / 4) * ((1 + (2 * δ / Γ)^2) / x) - ℏ * Γ / 2 = _
    rw [← hSquare]
    field_simp [hx.ne']
    ring
  constructor
  · have hNonneg : 0 ≤ (ℏ * Γ / 4) * ((x - 1)^2 / x) := by positivity
    rw [← hGap] at hNonneg
    exact sub_nonneg.mp hNonneg
  · rw [← sub_eq_zero, hGap, mul_eq_zero, or_iff_right hScale.ne', div_eq_zero_iff,
      or_iff_left hx.ne', pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), sub_eq_zero]
    dsimp [x]
    rw [abs_of_neg hRed, div_eq_iff hLinewidth.ne']
    constructor <;> intro h <;> linarith

end Coelestis.AMOPhysics
