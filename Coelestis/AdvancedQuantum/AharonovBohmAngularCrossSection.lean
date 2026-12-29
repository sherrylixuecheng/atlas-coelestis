import Coelestis.AdvancedQuantum.AharonovBohmAbelScattering

/-!
# QA-11 · Angular differential cross section of the Abel partial waves

The flux parameter α is in flux-quantum units, k is a positive wave number, and θ
is the angle relative to the incoming direction. The circle point is exp(i θ).
Use the two-dimensional normalization |A|²/(2πk) for the Abel series A. The sine
half-angle is nonzero exactly away from the forward ray. This convention agrees
with the commutative, zero-radius cross section in Falomir et al.,
Phys. Rev. D 66, 045018 (2002), Eq. (75), DOI 10.1103/PhysRevD.66.045018.

The chord identity turns the modulus on the unit circle into the half-angle formula.
The normalized intensity inherits integer flux periodicity and vanishes off-forward
exactly at integer flux. The scaled off-forward intensity θ² times the cross section
has a finite limit at zero, with positive coefficient for noninteger flux.

The scope is the prescribed partial waves and their ordinary intensity away from the
forward ray. The forward asymptotic approaches that ray through nonzero angles.

Catalogue id: QA-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Two-dimensional differential cross section of the Abel amplitude,
interpreted where the angle is away from the forward ray and k is positive. -/
noncomputable def abAngularCrossSection (k α θ : ℝ) : ℝ :=
  ‖abAbelAmplitude α (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 / (2 * Real.pi * k)

private theorem ab_angular_chord (θ : ℝ) :
    ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  ring

private theorem ab_sin_sq_fract (α : ℝ) :
    Real.sin (Real.pi * Int.fract α) ^ 2 = Real.sin (Real.pi * α) ^ 2 := by
  rw [Real.sin_sq_eq_half_sub, Real.sin_sq_eq_half_sub]
  have h : 2 * (Real.pi * α) =
      2 * (Real.pi * Int.fract α) + (⌊α⌋ : ℝ) * (2 * Real.pi) := by
    rw [Int.fract]
    ring
  rw [h, Real.cos_add_int_mul_two_pi]

private theorem ab_sin_flux_zero_iff (α : ℝ) :
    Real.sin (Real.pi * α) = 0 ↔ ∃ m : ℤ, α = (m : ℝ) := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    use m
    apply mul_left_cancel₀ Real.pi_ne_zero
    exact hm.symm.trans (mul_comm _ _)
  · rintro ⟨m, rfl⟩
    exact ⟨m, mul_comm _ _⟩

/-- The angular cross section in the ordinary two-dimensional normalization. -/
theorem ab_angular_cross_section_eq {k : ℝ} (hk : 0 < k) (α : ℝ) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    abAngularCrossSection k α θ =
      Real.sin (Real.pi * α) ^ 2 / (2 * Real.pi * k * Real.sin (θ / 2) ^ 2) := by
  rw [abAngularCrossSection, ab_abel_amplitude_modulus α (Complex.norm_exp_I_mul_ofReal θ),
    ab_angular_chord, ab_sin_sq_fract]
  field_simp [hk.ne', hθ, Real.pi_ne_zero]

/-- The normalized intensities of the regulated partial waves tend to the off-forward
differential cross section. -/
theorem ab_angular_cross_section_abel_limit {k : ℝ} (hk : 0 < k) (α : ℝ) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hr₁ : ∀ n, r n < 1) (hlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n =>
      ‖abAbelPartialWaves (Int.fract α) (r n) (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 /
        (2 * Real.pi * k)) atTop
      (𝓝 (Real.sin (Real.pi * α) ^ 2 / (2 * Real.pi * k * Real.sin (θ / 2) ^ 2))) := by
  let z := Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hz₁ : z ≠ 1 := by
    intro h
    have hChord := ab_angular_chord θ
    change ‖1 - z‖ ^ 2 = _ at hChord
    simp [h, hθ] at hChord
  rw [← ab_angular_cross_section_eq hk α hθ]
  exact ((ab_abel_scattering_limit α hz hz₁ r hr hr₁ hlim).norm.pow 2).div_const _

/-- An integer change of flux preserves the angular intensity. -/
theorem ab_angular_cross_section_integer_shift (k α θ : ℝ) (m : ℤ) :
    abAngularCrossSection k (α + m) θ = abAngularCrossSection k α θ := by
  unfold abAngularCrossSection
  rw [ab_abel_amplitude_integer_shift]

/-- At any nonforward angle the cross section vanishes exactly at integer flux. -/
theorem ab_angular_cross_section_zero_iff {k : ℝ} (hk : 0 < k) (α : ℝ) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    abAngularCrossSection k α θ = 0 ↔ ∃ m : ℤ, α = (m : ℝ) := by
  rw [ab_angular_cross_section_eq hk α hθ]
  have hD : 2 * Real.pi * k * Real.sin (θ / 2) ^ 2 ≠ 0 :=
    mul_ne_zero (by positivity : 0 < 2 * Real.pi * k).ne' (pow_ne_zero 2 hθ)
  rw [div_eq_zero_iff, or_iff_left hD, pow_eq_zero_iff two_ne_zero, ab_sin_flux_zero_iff]

/-- The punctured forward limit gives the coefficient of the inverse-square singularity.
The coefficient is strictly positive exactly at noninteger flux. -/
theorem ab_angular_cross_section_forward {k : ℝ} (hk : 0 < k) (α : ℝ) :
    Tendsto (fun θ : ℝ => θ ^ 2 * abAngularCrossSection k α θ) (𝓝[≠] 0)
        (𝓝 (2 * Real.sin (Real.pi * α) ^ 2 / (Real.pi * k))) ∧
      (0 < 2 * Real.sin (Real.pi * α) ^ 2 / (Real.pi * k) ↔
        ¬ ∃ m : ℤ, α = (m : ℝ)) := by
  let coefficient := 2 * Real.sin (Real.pi * α) ^ 2 / (Real.pi * k)
  have hD : 0 < Real.pi * k := mul_pos Real.pi_pos hk
  refine ⟨?_, ?_⟩
  · have hSinc : Tendsto (fun θ : ℝ => Real.sinc (θ / 2)) (𝓝[≠] 0) (𝓝 1) := by
      have hCont : ContinuousAt (fun θ : ℝ => Real.sinc (θ / 2)) 0 :=
        Real.continuous_sinc.continuousAt.comp (by fun_prop)
      simpa using hCont.tendsto.mono_left nhdsWithin_le_nhds
    have hScaled : Tendsto (fun θ : ℝ => coefficient / Real.sinc (θ / 2) ^ 2)
        (𝓝[≠] 0) (𝓝 coefficient) := by
      simpa only [Pi.div_def, one_pow, div_one] using
        (tendsto_const_nhds (x := coefficient)).div (hSinc.pow 2)
        (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
    refine hScaled.congr' ?_
    have hNear : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ∈ Set.Ioo (-Real.pi) Real.pi :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)
    filter_upwards [hNear, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)]
      with θ hθ hn
    have hθ₀ : θ ≠ 0 := hn
    have hSin : Real.sin (θ / 2) ≠ 0 := by
      apply (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos])
        (by linarith [hθ.2, Real.pi_pos])).not.mpr
      exact div_ne_zero hθ₀ two_ne_zero
    rw [ab_angular_cross_section_eq hk α hSin,
      Real.sinc_of_ne_zero (div_ne_zero hθ₀ two_ne_zero)]
    dsimp [coefficient]
    field_simp [hSin, hθ₀, hk.ne', Real.pi_ne_zero]
  · rw [div_pos_iff_of_pos_right hD, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]
    rw [sq_pos_iff]
    exact not_congr (ab_sin_flux_zero_iff α)

end Coelestis.AdvancedQuantum
