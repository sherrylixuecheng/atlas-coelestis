import Coelestis.Astrophysics.BondiPhysicalFields
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# AC-45 · Inner free-fall asymptotics of isothermal Bondi accretion

For the selected steady spherical isothermal branch, the normalized Mach profile
has a positive supersonic inner root. The dimensionless Bernoulli relation bounds
its squared Mach number by a multiple of the inverse radius, so the logarithmic
terms become negligible on that scale. The same relation identifies the first
logarithmic correction to the squared Mach number. Physical mass conservation
then determines the density coefficient from the free-fall speed.
This is a positive-radius Newtonian point-mass limit.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

/-- At a small fraction of the sonic radius, Mach has the free-fall coefficient two. -/
theorem bondi_isothermal_inner_mach (mach : ℝ → ℝ)
    (hMach : ∀ x, 0 < x → IsBondiIsothermalMach x (mach x)) :
    Tendsto (fun x : ℝ => Real.sqrt x * mach x) (𝓝[>] 0) (𝓝 2) := by
  have hId : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 1 :=
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have hBound {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : x * mach x ^ 2 ≤ 8 := by
    let w := mach x
    have hw := (hMach x hx).1
    have hEq := (hMach x hx).2.1
    change w ^ 2 / 2 - Real.log w = 2 * Real.log x + 2 / x - 3 / 2 at hEq
    have hLog := Real.log_le_sub_one_of_pos hw
    have hLow : w ^ 2 / 4 ≤ w ^ 2 / 2 - Real.log w := by
      nlinarith [sq_nonneg (w - 2)]
    have hUp : 2 * Real.log x + 2 / x - 3 / 2 ≤ 2 / x := by
      linarith [Real.log_nonpos hx.le hx1.le]
    rw [hEq] at hLow
    have h := mul_le_mul_of_nonneg_left (hLow.trans hUp) hx.le
    have hRight : x * (2 / x) = 2 := by field_simp
    rw [hRight] at h
    change x * w ^ 2 ≤ 8
    linarith
  have hXLog : Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
  have hMachLog : Tendsto (fun x : ℝ => x * Real.log (mach x)) (𝓝[>] 0) (𝓝 0) := by
    have hScale : Tendsto (fun x : ℝ => 8 * x) (𝓝[>] 0) (𝓝 0) := by
      simpa using hId.const_mul (8 : ℝ)
    have hUpper : Tendsto (fun x : ℝ => Real.sqrt (8 * x)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hScale
    refine squeeze_zero'
      (hSmall.mono fun x hx => mul_nonneg hx.1.le (Real.log_nonneg
        ((hMach x hx.1).2.2.1 hx.2).le)) ?_ hUpper
    filter_upwards [hSmall] with x hx
    have hw : 0 < mach x := (hMach x hx.1).1
    have hSqrt : (Real.sqrt (8 * x)) ^ 2 = 8 * x := Real.sq_sqrt (by positivity [hx.1])
    have hSq : (x * mach x) ^ 2 ≤ (Real.sqrt (8 * x)) ^ 2 := by
      rw [hSqrt]
      nlinarith only [mul_le_mul_of_nonneg_left (hBound hx.1 hx.2) hx.1.le]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hw]) hx.1.le).trans
      ((sq_le_sq₀ (mul_nonneg hx.1.le hw.le) (Real.sqrt_nonneg _)).mp hSq)
  have hFormula : Tendsto (fun x : ℝ =>
      4 + 4 * (x * Real.log x) + 2 * (x * Real.log (mach x)) - 3 * x)
      (𝓝[>] 0) (𝓝 4) := by
    simpa using (((hXLog.const_mul (4 : ℝ)).const_add (4 : ℝ)).add
      (hMachLog.const_mul (2 : ℝ))).sub (hId.const_mul (3 : ℝ))
  have hSquare : Tendsto (fun x : ℝ => x * mach x ^ 2) (𝓝[>] 0) (𝓝 4) := by
    refine hFormula.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hEq := (hMach x hx).2.1
    unfold bondiMachPotential bondiRadiusPotential at hEq
    linear_combination (norm := skip) -2 * x * hEq
    field_simp [hx.ne']
    ring
  have hSqrt : Tendsto (fun x : ℝ => Real.sqrt (x * mach x ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hSquare
    have hfour : Real.sqrt (4 : ℝ) = 2 := by norm_num
    simpa [Function.comp_def, hfour] using h
  refine hSqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.sqrt_mul hx.le, Real.sqrt_sq ((hMach x hx).1).le]

/-- After the inverse-radius and logarithmic terms, the inner squared Mach number
has a finite, explicitly normalized remainder. -/
theorem bondi_isothermal_inner_mach_log_correction (mach : ℝ → ℝ)
    (hMach : ∀ x, 0 < x → IsBondiIsothermalMach x (mach x)) :
    Tendsto (fun x : ℝ => mach x ^ 2 - 4 / x - 3 * Real.log x)
      (𝓝[>] 0) (𝓝 (2 * Real.log 2 - 3)) := by
  have hLog : Tendsto (fun x : ℝ => Real.log (Real.sqrt x * mach x))
      (𝓝[>] 0) (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp (bondi_isothermal_inner_mach mach hMach)
  have h := (hLog.const_mul (2 : ℝ)).sub_const 3
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.log_mul (Real.sqrt_pos.2 hx).ne' ((hMach x hx).1).ne',
    Real.log_sqrt hx.le]
  have hEq := (hMach x hx).2.1
  unfold bondiMachPotential bondiRadiusPotential at hEq
  linear_combination -2 * hEq

/-- The physical speed and density have the inner power laws fixed by gravity
and the conserved mass flux. -/
theorem bondi_isothermal_physical_inner_field (p : BondiPhysicalParameters) (mach : ℝ → ℝ)
    (hMach : ∀ x, 0 < x → IsBondiIsothermalMach x (mach x)) :
    Tendsto (fun r : ℝ => Real.sqrt r * bondiVelocity p (r / p.sonicRadius) (mach (r / p.sonicRadius))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * p.G * p.M))) ∧
    Tendsto (fun r : ℝ => r * Real.sqrt r * bondiDensity p (r / p.sonicRadius) (mach (r / p.sonicRadius))) (𝓝[>] 0)
      (𝓝 (p.massFlux / (4 * Real.pi * Real.sqrt (2 * p.G * p.M)))) := by
  have hrs := bondi_sonicRadius_pos p
  have hId : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx : Tendsto (fun r : ℝ => r / p.sonicRadius) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using hId.div_const p.sonicRadius
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_pos hr hrs
  have hGM : 0 < 2 * p.G * p.M := by positivity [p.hG, p.hM]
  have hSquare : (p.c * Real.sqrt p.sonicRadius * 2) ^ 2 = 2 * p.G * p.M := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hrs.le]
    unfold BondiPhysicalParameters.sonicRadius
    field_simp [p.hc.ne']
  have hCoeff : p.c * Real.sqrt p.sonicRadius * 2 = Real.sqrt (2 * p.G * p.M) := by
    have hPos : 0 ≤ p.c * Real.sqrt p.sonicRadius * 2 := by positivity [p.hc, hrs]
    exact (sq_eq_sq₀ hPos (Real.sqrt_nonneg _)).mp (hSquare.trans (Real.sq_sqrt hGM.le).symm)
  have hLimit := ((bondi_isothermal_inner_mach mach hMach).comp hx).const_mul (p.c * Real.sqrt p.sonicRadius)
  rw [hCoeff] at hLimit
  have hVel : Tendsto (fun r : ℝ => Real.sqrt r * bondiVelocity p (r / p.sonicRadius) (mach (r / p.sonicRadius)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (2 * p.G * p.M))) := by
    refine hLimit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hRad : Real.sqrt p.sonicRadius * Real.sqrt (r / p.sonicRadius) = Real.sqrt r := by
      rw [← Real.sqrt_mul hrs.le, show p.sonicRadius * (r / p.sonicRadius) = r by field_simp]
    dsimp [bondiVelocity, Function.comp_def]
    rw [← hRad]
    ring
  refine ⟨hVel, ?_⟩
  have hDen : 4 * Real.pi * Real.sqrt (2 * p.G * p.M) ≠ 0 := by positivity
  have hDensity := (tendsto_const_nhds (x := p.massFlux)).div
    (hVel.const_mul (4 * Real.pi)) hDen
  refine hDensity.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hxPos : 0 < r / p.sonicRadius := div_pos hr hrs
  have hwPos := (hMach _ hxPos).1
  have hDenr : 4 * Real.pi * (Real.sqrt r * bondiVelocity p (r / p.sonicRadius) (mach (r / p.sonicRadius))) ≠ 0 := by
    positivity [hr, (bondi_reconstruction_positive p hxPos hwPos).2]
  apply Eq.symm
  apply (eq_div_iff hDenr).2
  calc
    r * Real.sqrt r * bondiDensity p (r / p.sonicRadius) (mach (r / p.sonicRadius)) * (4 * Real.pi * (Real.sqrt r * bondiVelocity p (r / p.sonicRadius) (mach (r / p.sonicRadius)))) =
        4 * Real.pi * r * (Real.sqrt r) ^ 2 * bondiDensity p (r / p.sonicRadius) (mach (r / p.sonicRadius)) * bondiVelocity p (r / p.sonicRadius) (mach (r / p.sonicRadius)) := by ring
    _ = p.massFlux := by
      rw [Real.sq_sqrt hr.le]
      have hMass := bondi_reconstruction_continuity p hxPos hwPos
      rw [show p.sonicRadius * (r / p.sonicRadius) = r by field_simp] at hMass
      simpa [pow_two, mul_assoc] using hMass

end Coelestis.Astrophysics
