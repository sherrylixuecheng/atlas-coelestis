import Coelestis.Astrophysics.BondiPhysicalFields

/-!
# AC-16 · The far field of the selected isothermal Bondi branch

For the existing positive transonic Mach profile, the outer root is subsonic
and satisfies the dimensionless Bernoulli relation. Exponentiating that
relation gives an exact expression for radius squared times Mach number.
The subsonic bound makes Mach tend to zero and fixes the limit of its
radius-squared rescaling. The physical reconstruction then gives the ambient
density, vanishing inflow speed and the leading inverse-square speed from
mass conservation. The scope is the selected steady spherical isothermal
branch with positive gravitational constant, central mass, sound speed and
ambient density. Polytropic far-field matching and physical-field regularity
away from the sonic point are separate questions.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- The normalized Bernoulli relation determines the rescaled Mach number exactly. -/
theorem bondi_isothermal_radiusSq_mul_mach {x w : ℝ} (hx : 0 < x)
    (h : IsBondiIsothermalMach x w) :
    x ^ 2 * w = Real.exp (3 / 2 + w ^ 2 / 2 - 2 / x) := by
  have hpos := mul_pos (pow_pos hx 2) h.1
  have hlog := h.2.1
  unfold bondiMachPotential bondiRadiusPotential at hlog
  rw [← Real.exp_log hpos]
  congr 1
  rw [Real.log_mul (pow_ne_zero 2 hx.ne') h.1.ne', Real.log_pow]
  norm_num
  linarith only [hlog]

/-- Far from the accretor, the selected Mach number decays as
`exp (3 / 2)` times the inverse square of normalized radius. -/
theorem bondi_isothermal_far_mach :
    Tendsto bondiMachProfile atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ => x ^ 2 * bondiMachProfile x) atTop (𝓝 (Real.exp (3 / 2))) := by
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have houtside : ∀ᶠ x : ℝ in atTop, 1 < x := eventually_gt_atTop 1
  have hdecay : Tendsto (fun x : ℝ => Real.exp 2 * (x⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (hinv.pow 2).const_mul (Real.exp 2)
  have hsmall : Tendsto bondiMachProfile atTop (𝓝 0) := by
    refine squeeze_zero'
      (houtside.mono fun x hx => (bondiMachProfile_pos x (zero_lt_one.trans hx)).le) ?_ hdecay
    filter_upwards [houtside] with x hx
    have hxpos : 0 < x := by linarith
    have h := bondiMachProfile_spec x hxpos
    have hw : bondiMachProfile x < 1 := h.2.2.2.1 hx
    have hsq : bondiMachProfile x ^ 2 ≤ (1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ h.1.le hw.le 2
    have hrescale := bondi_isothermal_radiusSq_mul_mach hxpos h
    have hbound : x ^ 2 * bondiMachProfile x ≤ Real.exp 2 := by
      rw [hrescale, Real.exp_le_exp]
      nlinarith only [hsq, show 0 ≤ (2 : ℝ) / x by positivity]
    have hdiv : bondiMachProfile x ≤ Real.exp 2 / x ^ 2 :=
      (le_div_iff₀ (pow_pos hxpos 2)).2 ((mul_comm _ _).trans_le hbound)
    simpa only [div_eq_mul_inv, inv_pow] using hdiv
  refine ⟨hsmall, ?_⟩
  have htwo : Tendsto (fun x : ℝ => (2 : ℝ) / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 : ℝ)
  have hpow : Tendsto (fun x : ℝ => bondiMachProfile x ^ 2 / 2) atTop (𝓝 0) := by
    simpa using (hsmall.pow 2).div_const 2
  have hexp : Tendsto (fun x : ℝ => 3 / 2 + bondiMachProfile x ^ 2 / 2 - 2 / x)
      atTop (𝓝 (3 / 2)) := by
    simpa only [add_zero, sub_zero] using (hpow.const_add (3 / 2)).sub htwo
  refine (Real.continuous_exp.continuousAt.tendsto.comp hexp).congr' ?_
  filter_upwards [houtside] with x hx
  have hxpos : 0 < x := zero_lt_one.trans hx
  exact (bondi_isothermal_radiusSq_mul_mach hxpos (bondiMachProfile_spec x hxpos)).symm

/-- The reconstructed fields approach the ambient density and zero speed,
with the leading speed coefficient determined by the conserved accretion rate. -/
theorem bondi_isothermal_physical_far_field (p : BondiPhysicalParameters) :
    Tendsto (bondiPhysicalDensity p) atTop (𝓝 p.ρinf) ∧
      Tendsto (bondiPhysicalVelocity p) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => r ^ 2 * bondiPhysicalVelocity p r) atTop
        (𝓝 (p.massFlux / (4 * Real.pi * p.ρinf))) := by
  have hrs := bondi_sonicRadius_pos p
  have hx : Tendsto (fun r : ℝ => r / p.sonicRadius) atTop atTop := by
    exact (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_div_const hrs
  obtain ⟨hmach, hrescale⟩ := bondi_isothermal_far_mach
  have hd : Tendsto (bondiPhysicalDensity p) atTop (𝓝 p.ρinf) := by
    have h := (tendsto_const_nhds (x := p.ρinf * Real.exp (3 / 2))).div
      (hrescale.comp hx) (Real.exp_pos _).ne'
    change Tendsto (bondiPhysicalDensity p) atTop
      (𝓝 ((p.ρinf * Real.exp (3 / 2)) / Real.exp (3 / 2))) at h
    rwa [mul_div_cancel_right₀ _ (Real.exp_pos (3 / 2)).ne'] at h
  have hv : Tendsto (bondiPhysicalVelocity p) atTop (𝓝 0) := by
    have h := (hmach.comp hx).const_mul p.c
    change Tendsto (bondiPhysicalVelocity p) atTop (𝓝 (p.c * 0)) at h
    rwa [mul_zero] at h
  refine ⟨hd, hv, ?_⟩
  have hden : 4 * Real.pi * p.ρinf ≠ 0 := ne_of_gt (by positivity [Real.pi_pos, p.hρinf])
  have hquot := (tendsto_const_nhds (x := p.massFlux)).div
    (hd.const_mul (4 * Real.pi)) hden
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hdenr : 4 * Real.pi * bondiPhysicalDensity p r ≠ 0 :=
    ne_of_gt (by positivity [Real.pi_pos, (bondiPhysicalFields_positive p hr).1])
  apply Eq.symm
  apply (eq_div_iff hdenr).2
  calc
    (r ^ 2 * bondiPhysicalVelocity p r) * (4 * Real.pi * bondiPhysicalDensity p r) =
        4 * Real.pi * r ^ 2 * bondiPhysicalDensity p r * bondiPhysicalVelocity p r := by ring
    _ = p.massFlux := bondiPhysicalFields_continuity p hr

end Coelestis.Astrophysics
