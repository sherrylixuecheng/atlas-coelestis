import Coelestis.AMOPhysics.FanoConditionalPV
import Coelestis.AMOPhysics.FanoProfile
import Coelestis.AMOPhysics.FanoLineShape

/-!
# AM-28 · Uniform error for a frozen finite-band Fano profile

For one real discrete level and one finite continuum, freeze the real
principal-value shift, positive half-width and asymmetry at a reference
energy in the window. The shift and width controls are relative to the
reference half-width. The asymmetry and reduced detuning controls are
dimensionless. The result gives pointwise boundary limits for the actual
driven solutions with a uniform error over the chosen window. The
regulator tends to zero at each observation energy.

The comparison uses the normalized outgoing amplitude. Both reduced
denominators have norm at least one, and the profile maximum bounds the
sum of the norms when passing from amplitude to intensity. Fano (1961),
Sec. 2, after Eq. (21), describes the constant-parameter approximation.

Catalogue: AM-28. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

private theorem fixed_window_residue_norm (q : ℝ) :
    ‖(q : ℂ) - I‖ = Real.sqrt (1 + q ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg ((q : ℂ) - I)), Complex.sq_norm]
  congr 1
  simp [Complex.normSq_apply, pow_two, add_comm]

private theorem fixed_window_profile_norm (q ε : ℝ) :
    ‖fanoAmplitude ε ((q : ℂ) - I)‖ ^ 2 = fanoProfile q ε := by
  rw [Complex.sq_norm]
  simpa [fanoIntensity, fanoProfile] using
    fano_line_shape ε ((q : ℂ) - I) (by simp)

private theorem fixed_window_intensity_bound (q q₀ ε ε₀ η D : ℝ)
    (hq : |q - q₀| ≤ η) (hε : |ε - ε₀| ≤ D) :
    let K := Real.sqrt (1 + q₀ ^ 2)
    |fanoProfile q ε - fanoProfile q₀ ε₀| ≤ (2 * K + η) * (η + K * D) := by
  intro K
  let z : ℂ := (ε : ℂ) + I
  let z₀ : ℂ := (ε₀ : ℂ) + I
  let r : ℂ := (q : ℂ) - I
  let r₀ : ℂ := (q₀ : ℂ) - I
  let A := fanoAmplitude ε r
  let A₀ := fanoAmplitude ε₀ r₀
  have hz : 1 ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have hz₀ : 1 ≤ ‖z₀‖ := by simpa [z₀] using Complex.abs_im_le_norm z₀
  have hn (w : ℂ) (hw : 1 ≤ ‖w‖) : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  have hr : ‖r₀‖ = K := fixed_window_residue_norm q₀
  have hqr : ‖r - r₀‖ = |q - q₀| := by
    rw [show r - r₀ = ((q - q₀ : ℝ) : ℂ) by push_cast; dsimp [r, r₀]; ring]
    exact Complex.norm_real _
  have hd : ‖(ε₀ : ℂ) - (ε : ℂ)‖ = |ε - ε₀| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hsplit : A - A₀ = (r - r₀) / z + r₀ * ((ε₀ : ℂ) - ε) / (z * z₀) := by
    change (1 + r / z) - (1 + r₀ / z₀) = _
    field_simp [hn z hz, hn z₀ hz₀]
    dsimp [z, z₀]
    ring
  have hprod : 1 ≤ ‖z‖ * ‖z₀‖ := by
    simpa using mul_le_mul hz hz₀ zero_le_one (norm_nonneg _)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have happ : ‖A - A₀‖ ≤ η + K * D := calc
    ‖A - A₀‖ ≤ ‖(r - r₀) / z‖ + ‖r₀ * ((ε₀ : ℂ) - ε) / (z * z₀)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ ‖r - r₀‖ + ‖r₀‖ * ‖(ε₀ : ℂ) - ε‖ := by
      simp only [norm_div, norm_mul]
      exact add_le_add (div_le_self (norm_nonneg _) hz)
        (div_le_self (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hprod)
    _ ≤ η + K * D := by
      rw [hqr, hr, hd]
      exact add_le_add hq (mul_le_mul_of_nonneg_left hε hK)
  have hnormA (p t : ℝ) : ‖fanoAmplitude t ((p : ℂ) - I)‖ ≤ ‖(p : ℂ) - I‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [fixed_window_profile_norm, fixed_window_residue_norm, Real.sq_sqrt (by positivity)]
    exact (fano_profile_max p t).1
  have hsum : ‖A‖ + ‖A₀‖ ≤ 2 * K + η := calc
    ‖A‖ + ‖A₀‖ ≤ ‖r‖ + ‖r₀‖ := add_le_add (hnormA q ε) (hnormA q₀ ε₀)
    _ ≤ (η + K) + K := by
      have hrle : ‖r‖ ≤ ‖r - r₀‖ + ‖r₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (r - r₀) r₀
      rw [hqr, hr] at hrle
      rw [hr]
      exact add_le_add (hrle.trans (add_le_add hq le_rfl)) le_rfl
    _ = _ := by ring
  have hD : 0 ≤ η + K * D := (norm_nonneg _).trans happ
  rw [← fixed_window_profile_norm q ε, ← fixed_window_profile_norm q₀ ε₀]
  change |‖A‖ ^ 2 - ‖A₀‖ ^ 2| ≤ _
  rw [show ‖A‖ ^ 2 - ‖A₀‖ ^ 2 = (‖A‖ + ‖A₀‖) * (‖A‖ - ‖A₀‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hsum ((abs_norm_sub_norm_le A A₀).trans happ) (abs_nonneg _)
    ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hsum)

private theorem fixed_window_detuning_bound (N Δ Γ Γ₀ σ ρ R : ℝ)
    (hΓ : 0 < Γ) (hΓ₀ : 0 < Γ₀) (hρ : ρ < 1)
    (hshift : |Δ| ≤ σ * Γ₀) (hwidth : |Γ - Γ₀| ≤ ρ * Γ₀)
    (hwindow : |N| ≤ R * Γ₀) :
    |(N - Δ) / Γ - N / Γ₀| ≤ (σ + ρ * R) / (1 - ρ) := by
  have hlow : (1 - ρ) * Γ₀ ≤ Γ := by
    have h := (abs_le.mp hwidth).1
    linarith
  have hR : |N / Γ₀| ≤ R := by
    rw [abs_div, abs_of_pos hΓ₀]
    exact (div_le_iff₀ hΓ₀).mpr hwindow
  have hρnonneg : 0 ≤ ρ * Γ₀ := (abs_nonneg _).trans hwidth
  have hnum : |(-Δ) + (N / Γ₀) * (Γ₀ - Γ)| ≤ (σ + ρ * R) * Γ₀ := calc
    _ ≤ |Δ| + |N / Γ₀| * |Γ - Γ₀| := by
      simpa only [abs_neg, abs_mul, abs_sub_comm Γ₀ Γ] using
        abs_add_le (-Δ) ((N / Γ₀) * (Γ₀ - Γ))
    _ ≤ σ * Γ₀ + R * (ρ * Γ₀) :=
      add_le_add hshift (mul_le_mul hR hwidth (abs_nonneg _) ((abs_nonneg _).trans hR))
    _ = _ := by ring
  have hnonneg : 0 ≤ (σ + ρ * R) / (1 - ρ) :=
    div_nonneg (nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans hnum) hΓ₀) (sub_pos.mpr hρ).le
  rw [show (N - Δ) / Γ - N / Γ₀ = ((-Δ) + (N / Γ₀) * (Γ₀ - Γ)) / Γ by
        field_simp [hΓ.ne', hΓ₀.ne']; ring,
    abs_div, abs_of_pos hΓ, div_le_iff₀ hΓ]
  calc
    _ ≤ (σ + ρ * R) * Γ₀ := hnum
    _ = ((σ + ρ * R) / (1 - ρ)) * ((1 - ρ) * Γ₀) := by
      rw [← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr hρ.ne')]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hnonneg

/-- A quantitative frozen-center approximation to the normalized absorption of
the finite-band driven solution. Here `σ` controls the shift, `ρ < 1` the width,
`η` the asymmetry, and `R` the frozen reduced detuning over the window. -/
theorem fano_conditional_pv_fixed_window (a b E d x₀ σ ρ η R : ℝ)
    (W : Set ℝ) (c τ Scc Sct : ℝ → ℝ)
    (hx₀ : x₀ ∈ W) (hband : W ⊆ Ioo a b) (hc : Continuous c) (hτ : Continuous τ)
    (hcW : ∀ x ∈ W, c x ≠ 0) (hτW : ∀ x ∈ W, τ x ≠ 0)
    (hscc : ∀ x ∈ W, fanoFiniteBandPV a b x (fun u => c u ^ 2) (Scc x))
    (hsct : ∀ x ∈ W, fanoFiniteBandPV a b x (fun u => c u * τ u) (Sct x))
    (hρ : ρ < 1)
    (hshift : ∀ x ∈ W, |Scc x - Scc x₀| ≤ σ * (Real.pi * c x₀ ^ 2))
    (hwidth : ∀ x ∈ W, |Real.pi * c x ^ 2 - Real.pi * c x₀ ^ 2| ≤ ρ * (Real.pi * c x₀ ^ 2))
    (hasym : ∀ x ∈ W, |(d + Sct x) / (Real.pi * c x * τ x) -
      (d + Sct x₀) / (Real.pi * c x₀ * τ x₀)| ≤ η)
    (hwindow : ∀ x ∈ W, |x - E - Scc x₀| ≤ R * (Real.pi * c x₀ ^ 2)) :
    let Γ₀ := Real.pi * c x₀ ^ 2
    let q₀ := (d + Sct x₀) / (Real.pi * c x₀ * τ x₀)
    let K := Real.sqrt (1 + q₀ ^ 2)
    let B := (2 * K + η) * (η + K * ((σ + ρ * R) / (1 - ρ)))
    ∃ (L : ℝ → ℝ) (A : ℝ → ℝ → ℂ) (ψ : ℝ → ℝ → ℝ → ℂ),
      ∀ x ∈ W,
        (∀ r : ℝ, 0 < r → Continuous (ψ x r) ∧
          ((x : ℂ) + (r : ℂ) * I - E) * A x r - (∫ u in a..b, (c u : ℂ) * ψ x r u) = d ∧
          ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ x r u = (c u : ℂ) * A x r + τ u) ∧
        Tendsto (fun r => -(((d : ℂ) * A x r + ∫ u in a..b, (τ u : ℂ) * ψ x r u).im) /
          (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 (L x)) ∧
        L x = fanoProfile ((d + Sct x) / (Real.pi * c x * τ x))
          ((x - E - Scc x) / (Real.pi * c x ^ 2)) ∧
        |L x - fanoProfile q₀ ((x - E - Scc x₀) / Γ₀)| ≤ B := by
  intro Γ₀ q₀ K B
  have hΓ₀ : 0 < Γ₀ := mul_pos Real.pi_pos (sq_pos_of_ne_zero (hcW x₀ hx₀))
  let L (x : ℝ) : ℝ := fanoProfile ((d + Sct x) / (Real.pi * c x * τ x))
    ((x - E - Scc x) / (Real.pi * c x ^ 2))
  have hsol (x : ℝ) : ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ), x ∈ W →
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im) /
        (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 (L x)) := by
    by_cases hx : x ∈ W
    · obtain ⟨A, ψ, hdrive, hlim⟩ := fano_general_drive_conditional_pv_band_profile a b E d x
        (Scc x) (Sct x) c τ (hband hx).1 (hband hx).2 hc hτ (hcW x hx) (hτW x hx)
        (hscc x hx) (hsct x hx)
      exact ⟨A, ψ, fun _ => ⟨hdrive, hlim⟩⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose A ψ hdrive using hsol
  refine ⟨L, A, ψ, fun x hx => ⟨(hdrive x hx).1, (hdrive x hx).2, rfl, ?_⟩⟩
  have hΓ : 0 < Real.pi * c x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero (hcW x hx))
  have hdet := fixed_window_detuning_bound (x - E - Scc x₀) (Scc x - Scc x₀)
    (Real.pi * c x ^ 2) Γ₀ σ ρ R hΓ hΓ₀ hρ (hshift x hx) (hwidth x hx) (hwindow x hx)
  rw [show x - E - Scc x₀ - (Scc x - Scc x₀) = x - E - Scc x by ring] at hdet
  exact fixed_window_intensity_bound _ q₀ _ ((x - E - Scc x₀) / Γ₀) η
    ((σ + ρ * R) / (1 - ρ)) (hasym x hx) hdet

end Coelestis.AMOPhysics
