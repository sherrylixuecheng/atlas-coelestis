import Coelestis.Plasma.LorentzianWidthMismatch
import Coelestis.Plasma.LorentzianVelocityScattering

/-!
# Exponential velocity scattering for the two-width Lorentzian mode (PL-108)

The positive equilibrium width and the positive initial velocity width
give two positive exponential rates for a nonzero spatial Fourier mode.
The exact linear density is bounded by an exponential at the smaller
rate and hence is integrable in forward time. Duhamel reconstruction
identifies the actual self-consistent mode with the mode used in the
velocity L¹ scattering estimate. The construction is linear and uses
one spatial Fourier mode.
-/

set_option autoImplicit false
open MeasureTheory Set Filter Coelestis.Elasticity
open scoped Topology

namespace Coelestis.Plasma

/-- The smaller of the two streaming rates controls the exact density envelope. -/
theorem lorentzian_width_response_exp_bound (a b ω : ℝ) (C : ℂ)
    (hω : ω ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ‖lorentzianWidthResponse a b ω C t‖ ≤ 2 * ‖C‖ * Real.exp (-(min a b) * t) := by
  let d := a - b
  let r := min a b
  let D := d ^ 2 + ω ^ 2
  let E := Real.exp (-r * t)
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg d) (sq_pos_of_ne_zero hω)
  have hEa : Real.exp (-a * t) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht
  have hEb : Real.exp (-b * t) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht
  have hMix : |ω * d| ≤ D := by
    rw [abs_mul]
    dsimp [D]
    nlinarith [sq_abs ω, sq_abs d, sq_nonneg (|ω| - |d|), abs_nonneg ω, abs_nonneg d]
  have hTrig : |ω ^ 2 * Real.cos (ω * t) + ω * d * Real.sin (ω * t)| ≤ ω ^ 2 + |ω * d| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (ω ^ 2), abs_mul (ω * d), abs_of_nonneg (sq_nonneg ω)]
    exact add_le_add (mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have hN : |d ^ 2 * Real.exp (-b * t) +
      Real.exp (-a * t) * (ω ^ 2 * Real.cos (ω * t) + ω * d * Real.sin (ω * t))| ≤
      (2 * E) * D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (d ^ 2), abs_mul (Real.exp (-a * t)), abs_of_nonneg (sq_nonneg d),
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ d ^ 2 * E + E * (ω ^ 2 + |ω * d|) := by
        gcongr
      _ ≤ d ^ 2 * E + E * (ω ^ 2 + D) := by
        gcongr
      _ = _ := by dsimp [D]; ring
  change ‖C * (((d ^ 2 * Real.exp (-b * t) +
      Real.exp (-a * t) * (ω ^ 2 * Real.cos (ω * t) + ω * d * Real.sin (ω * t))) /
        D : ℝ) : ℂ)‖ ≤ 2 * ‖C‖ * E
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hD]
  calc
    _ ≤ ‖C‖ * (2 * E) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hD).mpr hN) (norm_nonneg _)
    _ = _ := by ring

/-- An actual self-consistent two-width Lorentzian mode scatters in velocity
L¹ with exponential error at rate min(w|k|, w₀|k|). -/
theorem lorentzian_kinetic_width_scattering (w w₀ k ω : ℝ) (C : ℂ)
    (hw : 0 < w) (hw₀ : 0 < w₀) (hk : k ≠ 0) (hω : ω ≠ 0) :
    let f₀ := fun v : ℝ => pnLorentzianSlope w₀ v * C
    let a := w * |k|
    let b := w₀ * |k|
    let ρ := lorentzianWidthResponse a b ω C
    let fLimit := lorentzianScatteringProfile f₀ ρ w k ω
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = f₀ v) ∧
      (∀ v s : ℝ, 0 ≤ s → HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
          lorentzianEquilibriumDerivative w v - (Complex.I * k * (v : ℂ)) * f s v) s) ∧
      (∀ t : ℝ, 0 ≤ t → (∫ v : ℝ, f t v) = ρ t) ∧ Integrable fLimit ∧
      let E := fun (t v : ℝ) => Complex.exp (Complex.I * k * t * v) * f t v - fLimit v
      (∀ t : ℝ, 0 ≤ t → Integrable (E t) ∧
        (∫ v : ℝ, ‖E t v‖) ≤
          (2 * ‖C‖ * Real.exp (-(min a b) * t) / min a b) *
            (∫ v : ℝ, ‖(-(ω : ℂ) ^ 2 / (Complex.I * k)) * lorentzianEquilibriumDerivative w v‖)) ∧
      Tendsto (fun t => ∫ v : ℝ, ‖E t v‖) atTop (𝓝 0) := by
  let f₀ := fun v : ℝ => pnLorentzianSlope w₀ v * C
  let a := w * |k|
  let b := w₀ * |k|
  let r := min a b
  let ρ := lorentzianWidthResponse a b ω C
  let fLimit := lorentzianScatteringProfile f₀ ρ w k ω
  have hr : 0 < r := lt_min (mul_pos hw (abs_pos.mpr hk)) (mul_pos hw₀ (abs_pos.mpr hk))
  have hρ : Continuous ρ := by unfold ρ lorentzianWidthResponse; fun_prop
  have hInitInt : Integrable f₀ := by
    have h := (integrable_inv_one_add_mul_sq (b := w₀⁻¹) (inv_ne_zero hw₀.ne')).const_mul
      ((Real.pi * w₀)⁻¹)
    have hLor : Integrable (pnLorentzianSlope w₀) := by
      apply (h.ofReal (𝕜 := ℂ)).congr
      filter_upwards with v
      unfold pnLorentzianSlope
      congr 1
      have hD : Real.pi * (w₀ ^ 2 + v ^ 2) ≠ 0 := by positivity
      apply (eq_div_iff hD).2
      field_simp [hw₀.ne', Real.pi_ne_zero]
    exact hLor.mul_const C
  have hEnvInt (u : ℝ) : IntegrableOn (fun t : ℝ => 2 * ‖C‖ * Real.exp (-r * t)) (Ioi u) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) u).const_mul _
  have hForwardBound (u : ℝ) (hu : 0 ≤ u) :
      ∀ᵐ t ∂volume.restrict (Ioi u), ‖ρ t‖ ≤ 2 * ‖C‖ * Real.exp (-r * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact lorentzian_width_response_exp_bound a b ω C hω t (hu.trans ht.le)
  have hρInt : IntegrableOn ρ (Ioi 0) :=
    (show Integrable _ (volume.restrict (Ioi (0 : ℝ))) from hEnvInt 0).mono'
      hρ.aestronglyMeasurable (hForwardBound 0 le_rfl)
  obtain ⟨f, hInit, hODE, hDensity⟩ := lorentzian_kinetic_width_response w w₀ k ω C hw hw₀ hk hω
  have hActual (t v : ℝ) (ht : 0 ≤ t) : f t v = lorentzianKineticMode f₀ ρ w k ω t v := by
    let S := fun s => (-(ω : ℂ) ^ 2 / (Complex.I * k)) * ρ s * lorentzianEquilibriumDerivative w v
    have hS : Continuous S := (hρ.const_mul _).mul_const _
    have hd := vlasov_mode_duhamel (Complex.I * k * v) (fun s => f s v) S t
      (fun s hs => by
        rw [uIcc_of_le ht] at hs
        simpa only [S, hDensity s hs.1] using hODE v s hs.1) hS
    rw [hd, hInit v]
    unfold lorentzianKineticMode
    have e (s : ℝ) : -(Complex.I * k * (v : ℂ)) * ((t : ℂ) - s) =
        -(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ) := by
      push_cast
      ring
    have e₀ : -(Complex.I * k * (v : ℂ)) * (t : ℂ) =
        -(Complex.I * k * (t : ℂ)) * (v : ℂ) := by ring
    simp only [e₀, e, S, f₀]
  obtain ⟨hState, hL1, hLimit⟩ := lorentzian_velocity_scattering f₀ ρ w k ω hw hρ hInitInt hρInt
  refine ⟨f, hInit, hODE, hDensity, hState, ⟨fun t ht => ?_, ?_⟩⟩
  · have hTail : (∫ s in Ioi t, ‖ρ s‖) ≤ 2 * ‖C‖ * Real.exp (-r * t) / r := by
      calc
        _ ≤ ∫ s in Ioi t, 2 * ‖C‖ * Real.exp (-r * s) :=
          integral_mono_ae (hρInt.mono_set (Ioi_subset_Ioi ht)).norm (hEnvInt t) (hForwardBound t ht)
        _ = _ := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr), neg_div_neg_eq, mul_div_assoc]
    dsimp only
    simp_rw [hActual t _ ht]
    exact ⟨(hL1 t ht).1, ((hL1 t ht).2).trans (mul_le_mul_of_nonneg_right hTail
      (integral_nonneg fun _ => norm_nonneg _))⟩
  · apply hLimit.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp_rw [hActual t _ ht]
    rfl

end Coelestis.Plasma
