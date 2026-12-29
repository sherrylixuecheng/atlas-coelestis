import Coelestis.Astrophysics.BondiPolytropicPositiveAxisUniqueness
import Coelestis.Astrophysics.BondiMonatomicInnerAsymptoticsAssembly
import Coelestis.Astrophysics.BondiPolytropicInnerField
import Coelestis.Astrophysics.BondiPolytropicLambdaLimits

/-!
# AC-54 · Sharp inner weight obstruction for critical Bondi convergence

For selected steady spherical Newtonian flows with common point-mass and ambient
parameters, the submonatomic free-fall speed coefficient is twice the critical
monatomic value. The density coefficients follow from the conserved flux, whose
dimensionless factor tends to one quarter. The different coefficients force
uniform errors at arbitrarily small radii, also for the first derivatives by
the mean value theorem on intervals [r, 2r].
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Astrophysics

private theorem positive_scale_tendsto_zero (k : ℝ) (hk : 0 < k) :
    Tendsto (fun r : ℝ => k * r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · simpa only [id_eq, mul_zero] using
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).const_mul k
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hk hr

private theorem density_limit_of_speed (ρ v : ℝ → ℝ) (C S : ℝ) (hS : S ≠ 0)
    (hMass : ∀ r > 0, r ^ 2 * ρ r * v r = C)
    (hVel : ∀ r > 0, 0 < v r)
    (hSpeed : Tendsto (fun r => r ^ (1 / 2 : ℝ) * v r) (𝓝[>] 0) (𝓝 S)) :
    Tendsto (fun r => r ^ (3 / 2 : ℝ) * ρ r) (𝓝[>] 0) (𝓝 (C / S)) := by
  refine (tendsto_const_nhds.div hSpeed hS).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  apply (div_eq_iff (mul_pos (Real.rpow_pos_of_pos hr _) (hVel r hr)).ne').2
  calc
    C = r ^ 2 * ρ r * v r := (hMass r hr).symm
    _ = (r ^ (3 / 2 : ℝ) * ρ r) * (r ^ (1 / 2 : ℝ) * v r) := by
      rw [show r ^ (2 : ℕ) = r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_add hr, show (3 / 2 : ℝ) + 1 / 2 = 2 by norm_num, Real.rpow_two]]
      ring

/-- Inner speed and density coefficients of selected critical polytropic flow
for a fixed exponent strictly below the monatomic endpoint. -/
theorem bondi_polytropic_critical_inner_physical_coefficients (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (ρ v : ℝ → ℝ)
    (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v) :
    Tendsto (fun r => r ^ (3 / 2 : ℝ) * ρ r) (𝓝[>] 0)
      (𝓝 (bondiPolytropicLambda γ * (p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3) /
        Real.sqrt (2 * p.G * p.M))) ∧
    Tendsto (fun r => r ^ (1 / 2 : ℝ) * v r) (𝓝[>] 0)
      (𝓝 (Real.sqrt (2 * p.G * p.M))) := by
  let b : ℝ := 2 / (5 - 3 * γ)
  let rs := p.G * p.M / (2 * (b * p.c ^ 2))
  let cs := p.c * Real.sqrt b
  let a := bondiPolytropicExponent γ
  let S := Real.sqrt (2 * p.G * p.M)
  have hδ : 0 < γ - 1 := sub_pos.mpr hγ₁
  have hb : 0 < b := div_pos (by norm_num) (by linarith)
  have hrs : 0 < rs := div_pos (mul_pos p.hG p.hM)
    (mul_pos (by norm_num) (mul_pos hb (pow_pos p.hc 2)))
  have hcs : 0 < cs := mul_pos p.hc (Real.sqrt_pos.2 hb)
  have hcsSq : cs ^ 2 = b * p.c ^ 2 := by
    dsimp [cs]
    rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity [p.hG, p.hM])
  obtain ⟨m, hm, _⟩ := bondi_polytropic_transonic_profile γ hγ₁ hγ₂
  have hSpeed : Tendsto (fun r => r ^ (1 / 2 : ℝ) * v r) (𝓝[>] 0) (𝓝 S) := by
    have hScaled := (bondi_polytropic_inner_sound_and_speed γ m hγ₁ hγ₂ hm).2
    have hScale : (Real.sqrt rs * cs) * 2 = S := by
      apply (sq_eq_sq₀ (by positivity) hS.le).1
      rw [mul_pow, mul_pow, Real.sq_sqrt hrs.le, hcsSq,
        Real.sq_sqrt (by positivity [p.hG, p.hM])]
      dsimp only [rs]
      field_simp [hb.ne', p.hc.ne']
    rw [← hScale]
    refine ((hScaled.comp (positive_scale_tendsto_zero rs⁻¹ (inv_pos.2 hrs))).const_mul
      (Real.sqrt rs * cs)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let x := r / rs
    let W := m x * x ^ 2
    have hx : 0 < x := div_pos hr hrs
    have hW : 0 < W := mul_pos (hm x hx).1 (pow_pos hx 2)
    obtain ⟨z, hz, hρ, hv⟩ :=
      bondi_polytropic_critical_mach_reconstruction p γ hγ₁ hγ₂ ρ v hFlow r hr
    have hzEq : z = m x :=
      (bondi_polytropic_mach_unique γ x hγ₁ hγ₂ hx).unique hz (hm x hx)
    change ρ r = p.ρinf * b ^ (1 / (γ - 1)) * (z * x ^ 2) ^ (- (2 / (γ + 1))) at hρ
    rw [hzEq] at hρ hv
    have hSound : bondiSoundSq γ p.c p.ρinf (ρ r) = cs ^ 2 * W ^ (-a) := by
      have hRatio : ρ r / p.ρinf = b ^ (1 / (γ - 1)) * W ^ (- (2 / (γ + 1))) := by
        rw [hρ]
        dsimp only [W]
        field_simp [p.hρinf.ne']
      have hExponent : - (2 / (γ + 1)) * (γ - 1) = -a := by
        unfold a bondiPolytropicExponent
        ring
      rw [bondiSoundSq, hRatio,
        Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hW.le _),
        ← Real.rpow_mul hb.le, ← Real.rpow_mul hW.le, div_mul_cancel₀ _ hδ.ne',
        Real.rpow_one, hExponent, hcsSq]
      ring
    have hRad : Real.sqrt rs * Real.sqrt x = Real.sqrt r := by
      rw [← Real.sqrt_mul hrs.le, show rs * x = r by dsimp [x]; field_simp]
    rw [hSound, Real.sqrt_mul (sq_nonneg cs), Real.sqrt_sq hcs.le] at hv
    have hxEq : rs⁻¹ * r = x := by
      dsimp only [x]
      rw [div_eq_mul_inv, mul_comm]
    simp only [Function.comp_apply, hxEq]
    change (Real.sqrt rs * cs) *
      (Real.sqrt x * m x * Real.sqrt (W ^ (-a))) = r ^ (1 / 2 : ℝ) * v r
    rw [← Real.sqrt_eq_rpow, hv, ← hRad]
    ring
  refine ⟨density_limit_of_speed ρ v _ S hS.ne' ?_ (fun r hr => (hFlow.1 r hr).2) hSpeed,
    hSpeed⟩
  intro r hr
  have hFlux := hFlow.2.1 r hr
  change 4 * Real.pi * r ^ 2 * ρ r * v r =
    4 * Real.pi * bondiPolytropicLambda γ * p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3 at hFlux
  apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
  linear_combination hFlux

private theorem bondi_inner_gaps (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ E > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), 1 < γ ∧ γ < 5 / 3 ∧
      ∃ D V : ℝ, E < |D| ∧ E < |V| ∧
        Tendsto (fun r => r ^ (3 / 2 : ℝ) * (ρ γ r - ρ₀ r)) (𝓝[>] 0) (𝓝 D) ∧
        Tendsto (fun r => r ^ (1 / 2 : ℝ) * (v γ r - v₀ r)) (𝓝[>] 0) (𝓝 V) := by
  let S := Real.sqrt (p.G * p.M / 2)
  let Q := p.G ^ 2 * p.M ^ 2 * p.ρinf / p.c ^ 3
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity [p.hG, p.hM])
  have hQ : 0 < Q := by dsimp [Q]; positivity [p.hG, p.hM, p.hc, p.hρinf]
  have hFreeFall : Real.sqrt (2 * p.G * p.M) = 2 * S := by
    rw [show 2 * p.G * p.M = 4 * (p.G * p.M / 2) by ring, Real.sqrt_mul (by norm_num)]
    norm_num [S]
  have hV₀ : Tendsto (fun r => r ^ (1 / 2 : ℝ) * v₀ r) (𝓝[>] 0) (𝓝 S) := by
    simp_rw [← Real.sqrt_eq_rpow]
    exact (bondi_monatomic_critical_inner_asymptotics p ρ₀ v₀ hEndpoint).2
  have hD₀ := density_limit_of_speed ρ₀ v₀ (Q / 4) S hS.ne' (fun r hr => by
    apply mul_left_cancel₀ (show 4 * Real.pi ≠ 0 by positivity)
    have hFlux := hEndpoint.2.2.2.1 r hr
    dsimp only [Q]
    linear_combination hFlux) (fun r hr => (hEndpoint.2.2.1 r hr).2.1) hV₀
  let W : ℝ → ℝ := fun γ => bondiPolytropicLambda γ * Q / (2 * S) - (Q / 4) / S
  have hW : Tendsto W (𝓝[<] (5 / 3 : ℝ)) (𝓝 (-(Q / (8 * S)))) := by
    have hAt : (1 / 4 : ℝ) * Q / (2 * S) - (Q / 4) / S = -(Q / (8 * S)) := by
      field_simp [hS.ne']
      ring
    simpa only [W, hAt] using
      ((bondi_polytropic_lambda_tendsto_monatomic.mul_const Q).div_const (2 * S)).sub_const
        ((Q / 4) / S)
  let E := min (Q / (16 * S)) (S / 2)
  have hE : 0 < E := lt_min (by positivity) (by positivity)
  have hEW : E < |-(Q / (8 * S))| := by
    refine (min_le_left _ _).trans_lt ?_
    rw [abs_neg, abs_of_pos (by positivity : 0 < Q / (8 * S))]
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  have hId : Tendsto (fun γ : ℝ => γ) (𝓝[<] (5 / 3 : ℝ)) (𝓝 (5 / 3 : ℝ)) :=
    nhdsWithin_le_nhds
  refine ⟨E, hE, ?_⟩
  filter_upwards [hW.abs.eventually (Ioi_mem_nhds hEW), self_mem_nhdsWithin,
    hId.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 5 / 3))]
    with γ hγD (hγ₂ : γ < 5 / 3) (hγ₁ : 1 < γ)
  obtain ⟨hD, hV⟩ :=
    bondi_polytropic_critical_inner_physical_coefficients p γ hγ₁ hγ₂ _ _ (hFamily γ hγ₁ hγ₂)
  rw [hFreeFall] at hD hV
  refine ⟨hγ₁, hγ₂, W γ, S, hγD, ?_, ?_, ?_⟩
  · rw [abs_of_pos hS]
    exact (min_le_right _ _).trans_lt (by linarith)
  · simpa only [W, mul_sub] using hD.sub hD₀
  · have hSub : 2 * S - S = S := by ring
    simpa only [hSub, mul_sub] using hV.sub hV₀

private theorem polytropic_classical_at (p : BondiPhysicalParameters)
    (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3) (ρ v : ℝ → ℝ)
    (hFlow : IsBondiPolytropicCriticalFlow p γ ρ v) (r : ℝ) (hr : 0 < r) :
    DifferentiableAt ℝ ρ r ∧ DifferentiableAt ℝ v r := by
  obtain ⟨d, u, _, _, hFields, hFlux, hBern, _, hInside, hSonic, hOutside⟩ :=
    bondi_polytropic_classical_global_solution p γ hγ₁ hγ₂
  have hClassical : IsBondiPolytropicCriticalFlow p γ d u :=
    ⟨fun x hx => ⟨(hFields x hx).1, (hFields x hx).2.1⟩, hFlux, hBern, hInside, hSonic, hOutside⟩
  obtain ⟨hd, hu⟩ :=
    bondi_polytropic_positive_axis_unique p γ hγ₁ hγ₂ ρ v d u hFlow hClassical
  exact ⟨(hFields r hr).2.2.1.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun x hx => hd hx),
    (hFields r hr).2.2.2.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hr) fun x hx => hu hx)⟩

private theorem one_lt_two_rpow (a : ℝ) (ha : 0 < a) : 1 < (2 : ℝ) ^ a := by
  have h := Real.rpow_lt_rpow (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 2) ha
  simpa only [Real.one_rpow] using h

private theorem small_radius_derivative_gap (f : ℝ → ℝ) (a L E : ℝ)
    (ha : 0 < a) (hGap : E < |L|)
    (hInner : Tendsto (fun r => r ^ a * f r) (𝓝[>] 0) (𝓝 L))
    (hf : ∀ r > 0, DifferentiableAt ℝ f r) :
    ∀ δ > 0, ∃ r ∈ Ioo 0 δ,
      (1 - ((2 : ℝ) ^ a)⁻¹) * E < (min r 1) ^ (a + 1) * |deriv f r| := by
  let k := ((2 : ℝ) ^ a)⁻¹
  have hk : k < 1 := inv_lt_one_of_one_lt₀ (one_lt_two_rpow a ha)
  have hThreshold : (1 - k) * E < |k * L - L| := by
    rw [show k * L - L = -((1 - k) * L) by ring, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hk)]
    exact mul_lt_mul_of_pos_left hGap (sub_pos.mpr hk)
  have h2 := hInner.comp (positive_scale_tendsto_zero 2 (by norm_num))
  have hSec : Tendsto (fun r => r ^ a * (f (2 * r) - f r)) (𝓝[>] 0) (𝓝 (k * L - L)) := by
    refine ((h2.const_mul k).sub hInner).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    change k * ((2 * r) ^ a * f (2 * r)) - r ^ a * f r = r ^ a * (f (2 * r) - f r)
    have hkMul : k * (2 : ℝ) ^ a = 1 :=
      inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one (one_lt_two_rpow a ha)))
    rw [Real.mul_rpow (by norm_num) hr.le, ← mul_assoc, ← mul_assoc, hkMul, one_mul, mul_sub]
  intro δ hδ
  have hId : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hRadius : (2 : ℝ) * 0 < min δ 1 := by
    rw [mul_zero]
    exact lt_min hδ one_pos
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 2 * r < min δ 1 ∧
      (1 - k) * E < |r ^ a * (f (2 * r) - f r)| := by
    filter_upwards [self_mem_nhdsWithin, (hId.const_mul (2 : ℝ)).eventually (Iio_mem_nhds hRadius),
      hSec.abs.eventually (Ioi_mem_nhds hThreshold)] with r hr hs hBound
    exact ⟨hr, hs, hBound⟩
  obtain ⟨r, hr, hs, hBound⟩ := hSmall.exists
  obtain ⟨c, hc, hMVT⟩ := exists_deriv_eq_slope f (show r < 2 * r by linarith)
    (fun x hx => (hf x (hr.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (hr.trans hx.1)).differentiableWithinAt)
  have hc₀ := hr.trans hc.1
  have hc₁ := hc.2.trans (hs.trans_le (min_le_right δ 1))
  refine ⟨c, ⟨hc₀, hc.2.trans (hs.trans_le (min_le_left δ 1))⟩, ?_⟩
  rw [show ((2 : ℝ) ^ a)⁻¹ = k by rfl, min_eq_left hc₁.le]
  have hR : r ^ (a + 1) * |deriv f c| = |r ^ a * (f (2 * r) - f r)| := by
    rw [hMVT, show 2 * r - r = r by ring, abs_div, abs_of_pos hr,
      Real.rpow_add hr, Real.rpow_one, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    field_simp [hr.ne']
  rw [← hR] at hBound
  exact hBound.trans_le
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.le hc.1.le (by positivity)) (abs_nonneg _))

/-- A common positive error persists at arbitrarily small radii for both fields,
even for exponents arbitrarily close to the endpoint. -/
theorem bondi_physical_fields_critical_weight_obstruction (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
      ∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (3 / 2 : ℝ) * |ρ γ r - ρ₀ r| ∧
        ε < (min r 1) ^ (1 / 2 : ℝ) * |v γ r - v₀ r| := by
  obtain ⟨E, hE, hGaps⟩ := bondi_inner_gaps p ρ v ρ₀ v₀ hFamily hEndpoint
  refine ⟨E, hE, hGaps.mono ?_⟩
  rintro γ ⟨_, _, D, V, hD, hV, hDensity, hSpeed⟩ δ hδ
  have hId : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < min δ 1 ∧
      E < |r ^ (3 / 2 : ℝ) * (ρ γ r - ρ₀ r)| ∧ E < |r ^ (1 / 2 : ℝ) * (v γ r - v₀ r)| := by
    filter_upwards [self_mem_nhdsWithin, hId.eventually (Iio_mem_nhds (lt_min hδ one_pos)),
      hDensity.abs.eventually (Ioi_mem_nhds hD), hSpeed.abs.eventually (Ioi_mem_nhds hV)]
      with r hr hs hρ hv
    exact ⟨hr, hs, hρ, hv⟩
  obtain ⟨r, hr, hs, hρ, hv⟩ := hSmall.exists
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)] at hρ hv
  refine ⟨r, ⟨hr, hs.trans_le (min_le_left _ _)⟩, ?_⟩
  rw [min_eq_left (hs.trans_le (min_le_right _ _)).le]
  exact ⟨hρ, hv⟩

/-- Each first derivative has an error bounded away from zero at arbitrarily
small radii under its borderline power weight. -/
theorem bondi_radial_derivatives_critical_weight_obstruction (p : BondiPhysicalParameters)
    (ρ v : ℝ → ℝ → ℝ) (ρ₀ v₀ : ℝ → ℝ)
    (hFamily : ∀ γ : ℝ, 1 < γ → γ < 5 / 3 → IsBondiPolytropicCriticalFlow p γ (ρ γ) (v γ))
    (hEndpoint : IsBondiMonatomicCriticalFlow p ρ₀ v₀) :
    ∃ ε > 0, ∀ᶠ γ in 𝓝[<] (5 / 3 : ℝ), ∀ δ > 0,
      (∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (5 / 2 : ℝ) * |deriv (ρ γ) r - deriv ρ₀ r|) ∧
      (∃ r ∈ Ioo 0 δ, ε < (min r 1) ^ (3 / 2 : ℝ) * |deriv (v γ) r - deriv v₀ r|) := by
  obtain ⟨E, hE, hGaps⟩ := bondi_inner_gaps p ρ v ρ₀ v₀ hFamily hEndpoint
  let eD := (1 - ((2 : ℝ) ^ (3 / 2 : ℝ))⁻¹) * E
  let eV := (1 - ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹) * E
  have hPower (a : ℝ) (ha : 0 < a) : 0 < 1 - ((2 : ℝ) ^ a)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_two_rpow a ha))
  refine ⟨min eD eV, lt_min (mul_pos (hPower _ (by norm_num)) hE)
    (mul_pos (hPower _ (by norm_num)) hE), hGaps.mono ?_⟩
  rintro γ ⟨hγ₁, hγ₂, D, V, hD, hV, hDensity, hSpeed⟩ δ hδ
  have hDiff (r : ℝ) (hr : 0 < r) :=
    polytropic_classical_at p γ hγ₁ hγ₂ (ρ γ) (v γ) (hFamily γ hγ₁ hγ₂) r hr
  have hEndDiff (r : ℝ) (hr : 0 < r) := (hEndpoint.2.2.1 r hr).2.2
  obtain ⟨rd, hrd, hrdGap⟩ := small_radius_derivative_gap (fun r => ρ γ r - ρ₀ r)
    (3 / 2) D E (by norm_num) hD hDensity
    (fun r hr => (hDiff r hr).1.sub (hEndDiff r hr).1) δ hδ
  obtain ⟨rv, hrv, hrvGap⟩ := small_radius_derivative_gap (fun r => v γ r - v₀ r)
    (1 / 2) V E (by norm_num) hV hSpeed
    (fun r hr => (hDiff r hr).2.sub (hEndDiff r hr).2) δ hδ
  rw [deriv_fun_sub (hDiff rd hrd.1).1 (hEndDiff rd hrd.1).1,
    show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hrdGap
  rw [deriv_fun_sub (hDiff rv hrv.1).2 (hEndDiff rv hrv.1).2,
    show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hrvGap
  exact ⟨⟨rd, hrd, (min_le_left _ _).trans_lt hrdGap⟩,
    ⟨rv, hrv, (min_le_right _ _).trans_lt hrvGap⟩⟩

end Coelestis.Astrophysics
