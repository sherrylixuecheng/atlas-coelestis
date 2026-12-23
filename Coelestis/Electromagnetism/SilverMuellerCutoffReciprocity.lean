import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EL-64 · Lorentz reciprocity under a Silver–Müller condition, by a smooth radial cutoff (part of EL-45)

Statements, setting, assumptions and what is not covered:
`CoelestisStatements/Electromagnetism/SilverMuellerCutoffReciprocity.lean`.

**Proof sketch.** Cutoff lemma: let `χ(t) = smoothTransition ((4 − t)/3)` (equal to `1` for
`t ≤ 1`, to `0` for `t ≥ 4`) and `φ_R(x) = χ(‖x‖²/R²)`, a `C¹` compactly supported function. For
each coordinate, Mathlib's whole-space integration by parts
(`integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable`) gives
`∫ φ_R ∇ · F = −∫ ∇φ_R · F`. By the chain rule `∇φ_R · F = χ'(‖x‖²/R²) (2‖x‖/R²) (x̂ · F)`,
which vanishes off the shell `R ≤ ‖x‖ ≤ 2R` and is bounded there by `(4K/R) |x̂ · F|` with
`K = sup |χ'|`. Once `R` exceeds the support radius of `∇ · F`, `φ_R ∇ · F = ∇ · F`, so
`|∫ ∇ · F| ≤ 4K R⁻¹ ∫_{shell} |x̂ · F| → 0`.
Silver–Müller cancellation: by the cyclic triple product, `n · (e₁ × h₂) = e₁ · (h₂ × n)`, so
`b n · (e₁ × h₂) = a e₁ · e₂ − e₁ · r₂`; the symmetric term `a e₁ · e₂` cancels in the
antisymmetric combination. Reciprocity: Young's inequality `uv ≤ (t/2)u² + v²/(2t)` bounds the
shell average of `|x̂ · (E₁ × H₂ − E₂ × H₁)|` by `(3/‖b‖)(t C + (shell residual averages)/(2t))`;
choosing `t` small and then `R` large makes it arbitrarily small, and the cutoff lemma applies to
the flux, whose divergence `E₂ · J₁ − E₁ · J₂` has compact support. The pointwise condition gives
the `L²` one because the shell lies in the ball of radius `2R`, of volume `(2R)³` times that of the
unit ball.

Catalogue id EL-64 (part of EL-45).
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Matrix

namespace Coelestis.Electromagnetism

/-- Physical space `ℝ³`. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Partial derivative `∂ᵢ F_j` at `x` of a complex vector field `F : ℝ³ → ℂ³`. -/
noncomputable def cutoffPartial (F : R3 → Fin 3 → ℂ) (i j : Fin 3) (x : R3) : ℂ :=
  fderiv ℝ (fun y => F y j) x (EuclideanSpace.single i 1)

/-- Divergence `∇ · F = ∑ᵢ ∂ᵢFᵢ` of a complex vector field. -/
noncomputable def cutoffDiv (F : R3 → Fin 3 → ℂ) (x : R3) : ℂ :=
  ∑ i, cutoffPartial F i i x

/-- The complexified unit radial vector `x̂ = x/‖x‖` (equal to `0` at the origin). -/
noncomputable def radialUnitC (x : R3) : Fin 3 → ℂ :=
  fun i => ((x i / ‖x‖ : ℝ) : ℂ)

/-- The radial shell `{x | R ≤ ‖x‖ ≤ 2R}`. -/
def radialShell (R : ℝ) : Set R3 :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R}

/-- The Silver–Müller residual `r = a E − b (H × x̂)`; in vacuum `a = √ε₀`, `b = √μ₀`. -/
noncomputable def silverMuellerResidual (a b : ℂ) (E H : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  a • E x - b • (H x ⨯₃ radialUnitC x)

/-- The reciprocity flux `E₁ × H₂ − E₂ × H₁`. -/
def reciprocityFluxSM (E₁ H₁ E₂ H₂ : R3 → Fin 3 → ℂ) (x : R3) : Fin 3 → ℂ :=
  E₁ x ⨯₃ H₂ x - E₂ x ⨯₃ H₁ x

/-- Silver–Müller cancellation, exact form. For any vectors `n`, `e₁`, `h₁`, `e₂`, `h₂` and
constants `a`, `b`, with residuals `rᵢ = a eᵢ − b (hᵢ × n)`:
`b (n · (e₁ × h₂ − e₂ × h₁)) = e₂ · r₁ − e₁ · r₂`. -/
theorem silverMueller_flux_identity (a b : ℂ) (n e₁ h₁ e₂ h₂ : Fin 3 → ℂ) :
    b * (n ⬝ᵥ (e₁ ⨯₃ h₂ - e₂ ⨯₃ h₁)) =
      e₂ ⬝ᵥ (a • e₁ - b • (h₁ ⨯₃ n)) - e₁ ⬝ᵥ (a • e₂ - b • (h₂ ⨯₃ n)) := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  simp
  ring

private lemma norm_dotProduct_le_three (u v : Fin 3 → ℂ) : ‖u ⬝ᵥ v‖ ≤ 3 * (‖u‖ * ‖v‖) := by
  unfold dotProduct
  calc ‖∑ i, u i * v i‖ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖u‖ * ‖v‖ := by
        gcongr with i
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _)
          (norm_nonneg _)
    _ = 3 * (‖u‖ * ‖v‖) := by simp

/-- Silver–Müller cancellation, bound form (sup norm on `ℂ³`):
`‖b‖ ‖n · (e₁ × h₂ − e₂ × h₁)‖ ≤ 3 (‖e₂‖ ‖r₁‖ + ‖e₁‖ ‖r₂‖)`. -/
theorem silverMueller_flux_bound (a b : ℂ) (n e₁ h₁ e₂ h₂ : Fin 3 → ℂ) :
    ‖b‖ * ‖n ⬝ᵥ (e₁ ⨯₃ h₂ - e₂ ⨯₃ h₁)‖ ≤
      3 * (‖e₂‖ * ‖a • e₁ - b • (h₁ ⨯₃ n)‖ + ‖e₁‖ * ‖a • e₂ - b • (h₂ ⨯₃ n)‖) := by
  rw [← norm_mul, silverMueller_flux_identity]
  calc _ ≤ ‖e₂ ⬝ᵥ (a • e₁ - b • (h₁ ⨯₃ n))‖ + ‖e₁ ⬝ᵥ (a • e₂ - b • (h₂ ⨯₃ n))‖ := norm_sub_le _ _
    _ ≤ _ := by
      have := norm_dotProduct_le_three e₂ (a • e₁ - b • (h₁ ⨯₃ n))
      have := norm_dotProduct_le_three e₁ (a • e₂ - b • (h₂ ⨯₃ n))
      linarith

/-- The cutoff profile `χ(t) = smoothTransition ((4 − t)/3)`. -/
noncomputable def cutoffProfile (t : ℝ) : ℝ := Real.smoothTransition ((4 - t) / 3)

private lemma contDiff_cutoffProfile : ContDiff ℝ 1 cutoffProfile := by
  unfold cutoffProfile
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private lemma cutoffProfile_eq_one {t : ℝ} (ht : t ≤ 1) : cutoffProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

private lemma cutoffProfile_eq_zero {t : ℝ} (ht : 4 ≤ t) : cutoffProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

private lemma deriv_cutoffProfile_eq_zero {t : ℝ} (ht : t < 1 ∨ 4 < t) : deriv cutoffProfile t = 0 := by
  rcases ht with ht | ht
  · have : cutoffProfile =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs using cutoffProfile_eq_one (le_of_lt hs)
    rw [this.deriv_eq]; simp
  · have : cutoffProfile =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using cutoffProfile_eq_zero (le_of_lt hs)
    rw [this.deriv_eq]; simp

private lemma exists_bound_deriv_cutoffProfile : ∃ K, 0 ≤ K ∧ ∀ t, |deriv cutoffProfile t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (contDiff_cutoffProfile.continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨K, hK0, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1 : ℝ) 4
  · exact hK t ht
  · rw [deriv_cutoffProfile_eq_zero]
    · simpa using hK0
    · simp only [Set.mem_Icc, not_and_or, not_le] at ht; exact ht

/-- The radial cutoff `φ_R(x) = χ(‖x‖²/R²)`. -/
noncomputable def radialCutoff (R : ℝ) (x : R3) : ℝ := cutoffProfile (‖x‖ ^ 2 / R ^ 2)

lemma contDiff_radialCutoff (R : ℝ) : ContDiff ℝ 1 (radialCutoff R) := by
  unfold radialCutoff
  exact contDiff_cutoffProfile.comp ((contDiff_norm_sq ℝ).div_const _)

private lemma hasFDerivAt_radialCutoff (R : ℝ) (x : R3) :
    HasFDerivAt (radialCutoff R)
      (deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) • ((R ^ 2)⁻¹ • (2 • innerSL ℝ x))) x := by
  have h1 : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2 / R ^ 2) ((R ^ 2)⁻¹ • (2 • innerSL ℝ x)) x := by
    have := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (R ^ 2)⁻¹
    convert this using 1
    funext y; simp [div_eq_inv_mul]
  have h2 : HasDerivAt cutoffProfile (deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)) (‖x‖ ^ 2 / R ^ 2) :=
    ((contDiff_cutoffProfile.differentiable (by norm_num)) _).hasDerivAt
  exact h2.comp_hasFDerivAt x h1

private lemma fderiv_radialCutoff_single (R : ℝ) (x : R3) (i : Fin 3) :
    fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) =
      deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) * (2 * x i / R ^ 2) := by
  rw [(hasFDerivAt_radialCutoff R x).fderiv]
  simp only [_root_.smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, one_mul, conj_trivial]
  ring


lemma radialCutoff_eq_one {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) : radialCutoff R x = 1 := by
  apply cutoffProfile_eq_one
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma radialCutoff_eq_zero {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    radialCutoff R x = 0 := by
  apply cutoffProfile_eq_zero
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma hasCompactSupport_radialCutoff {R : ℝ} (hR : 0 < R) : HasCompactSupport (radialCutoff R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (2 * R)) (fun x hx => ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact radialCutoff_eq_zero hR hx.le

lemma isCompact_radialShell (R : ℝ) : IsCompact (radialShell R) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact Metric.isBounded_closedBall.subset
      (fun x hx => mem_closedBall_zero_iff.2 hx.2 : radialShell R ⊆ Metric.closedBall (0 : R3) (2 * R))

lemma measurableSet_radialShell (R : ℝ) : MeasurableSet (radialShell R) :=
  ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).measurableSet

private lemma continuousAt_radialUnitC {x : R3} (hx : x ≠ 0) : ContinuousAt radialUnitC x := by
  refine continuousAt_pi.2 fun i => ?_
  exact Complex.continuous_ofReal.continuousAt.comp
    (ContinuousAt.div (by fun_prop) continuous_norm.continuousAt (norm_ne_zero_iff.2 hx))

private lemma continuousOn_radial_dot {R : ℝ} (hR : 0 < R) {F : R3 → Fin 3 → ℂ} (hF : Continuous F) :
    ContinuousOn (fun x => ‖radialUnitC x ⬝ᵥ F x‖) (radialShell R) := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h; have h1 := hx.1; rw [h, norm_zero] at h1; linarith
  have hn := continuousAt_radialUnitC hx0
  have hc : ContinuousAt (fun x => radialUnitC x ⬝ᵥ F x) x := by
    unfold dotProduct
    have hn' : ∀ i, ContinuousAt (fun x => radialUnitC x i) x := fun i => continuousAt_pi.1 hn i
    have hF' : ∀ i, Continuous (fun x => F x i) := fun i => continuous_pi_iff.1 hF i
    fun_prop
  exact hc.norm.continuousWithinAt

private lemma sum_coord_mul_eq (x : R3) (v : Fin 3 → ℂ) :
    ∑ i, ((x i : ℝ) : ℂ) * v i = (‖x‖ : ℂ) * (radialUnitC x ⬝ᵥ v) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
    simp only [dotProduct, radialUnitC, Finset.mul_sum, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

private lemma sum_fderiv_radialCutoff_smul (R : ℝ) (F : R3 → Fin 3 → ℂ) (x : R3) :
    ∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i =
      ((deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2) * (2 / R ^ 2) : ℝ) : ℂ) *
        ((‖x‖ : ℂ) * (radialUnitC x ⬝ᵥ F x)) := by
  rw [← sum_coord_mul_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_radialCutoff_single, Complex.real_smul]
  push_cast; ring

lemma norm_sum_fderiv_radialCutoff_le {R K : ℝ} (hR : 0 < R)
    (hK : ∀ t, |deriv cutoffProfile t| ≤ K) (F : R3 → Fin 3 → ℂ) (x : R3) :
    ‖∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i‖ ≤
      (radialShell R).indicator (fun x => 4 * K * R⁻¹ * ‖radialUnitC x ⬝ᵥ F x‖) x := by
  rw [sum_fderiv_radialCutoff_smul]
  by_cases hx : x ∈ radialShell R
  · rw [Set.indicator_of_mem hx, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / R ^ 2)]
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
    have h1 := hK (‖x‖ ^ 2 / R ^ 2)
    have h2 : ‖x‖ ≤ 2 * R := hx.2
    have hn := norm_nonneg (radialUnitC x ⬝ᵥ F x)
    have key : |deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) * ‖x‖ ≤ 4 * K * R⁻¹ := by
      calc |deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) * ‖x‖
          ≤ K * (2 / R ^ 2) * (2 * R) := by gcongr
        _ = 4 * K * R⁻¹ := by field_simp; ring
    calc |deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) * (‖x‖ * ‖radialUnitC x ⬝ᵥ F x‖)
        = (|deriv cutoffProfile (‖x‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) * ‖x‖) * ‖radialUnitC x ⬝ᵥ F x‖ := by
          ring
      _ ≤ 4 * K * R⁻¹ * ‖radialUnitC x ⬝ᵥ F x‖ := by gcongr
  · rw [Set.indicator_of_notMem hx, deriv_cutoffProfile_eq_zero]
    · simp
    · simp only [radialShell, Set.mem_ofPred_eq, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · left; rw [div_lt_one (by positivity)]
        exact pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num)
      · right; rw [lt_div_iff₀ (by positivity)]; nlinarith


lemma integral_radialCutoff_mul_div {R : ℝ} (hR : 0 < R) (F : R3 → Fin 3 → ℂ)
    (hF : ContDiff ℝ 1 F) :
    ∫ x, radialCutoff R x • cutoffDiv F x =
      -∫ x, ∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i := by
  have hφ := contDiff_radialCutoff R
  have hφs := hasCompactSupport_radialCutoff hR
  have hφd : Differentiable ℝ (radialCutoff R) := hφ.differentiable (by norm_num)
  have hφ'c : ∀ v : R3, Continuous (fun x => fderiv ℝ (radialCutoff R) x v) := fun v =>
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFi : ∀ i, ContDiff ℝ 1 (fun y => F y i) := fun i => contDiff_pi.1 hF i
  have hFi'c : ∀ i (v : R3), Continuous (fun x => fderiv ℝ (fun y => F y i) x v) := fun i v =>
    ((hFi i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have int1 : ∀ i, Integrable (fun x =>
      fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i) := fun i =>
    ((hφ'c _).smul (hFi i).continuous).integrable_of_hasCompactSupport
      ((hφs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).smul_right)
  have int2 : ∀ i, Integrable (fun x => radialCutoff R x • cutoffPartial F i i x) := fun i =>
    (hφ.continuous.smul (hFi'c i _)).integrable_of_hasCompactSupport hφs.smul_right
  have int3 : ∀ i, Integrable (fun x => radialCutoff R x • F x i) := fun i =>
    (hφ.continuous.smul (hFi i).continuous).integrable_of_hasCompactSupport hφs.smul_right
  have ibp : ∀ i, ∫ x, radialCutoff R x • cutoffPartial F i i x =
      -∫ x, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i := fun i =>
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (int1 i) (int2 i) (int3 i)
      (fun x _ => hφd x) (fun x _ => ((hFi i).differentiable (by norm_num)) x)
  simp only [cutoffDiv, Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => int2 i), integral_finsetSum _ (fun i _ => int1 i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp i

/-- Abstract cutoff lemma. A `C¹` complex vector field on `ℝ³` whose divergence has compact
support and whose radial component has vanishing shell average,
`R⁻¹ ∫_{R ≤ ‖x‖ ≤ 2R} |x̂ · F| → 0`, has divergence integrating to zero. -/
theorem integral_div_eq_zero_of_shell_flux (F : R3 → Fin 3 → ℂ) (hF : ContDiff ℝ 1 F)
    (hDivSupport : HasCompactSupport (cutoffDiv F))
    (hShellFlux : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖)
      atTop (𝓝 0)) :
    ∫ x, cutoffDiv F x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hDivSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨K, hK0, hK⟩ := exists_bound_deriv_cutoffProfile
  have hbound : ∀ R, max R₀ 1 ≤ R →
      ‖∫ x, cutoffDiv F x‖ ≤ 4 * K * (R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖) := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR)
    have hcut : (fun x => cutoffDiv F x) = fun x => radialCutoff R x • cutoffDiv F x := by
      funext x
      by_cases hx : cutoffDiv F x = 0
      · simp [hx]
      · have hxs : x ∈ Metric.closedBall (0 : R3) R₀ := hR₀ (subset_tsupport _ hx)
        rw [Metric.mem_closedBall, dist_zero_right] at hxs
        rw [radialCutoff_eq_one hRpos (le_trans hxs (le_trans (le_max_left _ _) hR)), one_smul]
    have hInt : IntegrableOn (fun x => 4 * K * R⁻¹ * ‖radialUnitC x ⬝ᵥ F x‖) (radialShell R) :=
      (continuousOn_const.mul (continuousOn_radial_dot hRpos hF.continuous)).integrableOn_compact
        (isCompact_radialShell R)
    rw [hcut, integral_radialCutoff_mul_div hRpos F hF, norm_neg]
    calc ‖∫ x, ∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i‖
        ≤ ∫ x, ‖∑ i, fderiv ℝ (radialCutoff R) x (EuclideanSpace.single i 1) • F x i‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (radialShell R).indicator (fun x => 4 * K * R⁻¹ * ‖radialUnitC x ⬝ᵥ F x‖) x :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            (hInt.integrable_indicator (measurableSet_radialShell R))
            (Eventually.of_forall fun x => norm_sum_fderiv_radialCutoff_le hRpos hK F x)
      _ = 4 * K * (R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖) := by
          rw [integral_indicator (measurableSet_radialShell R), integral_const_mul]
          ring
  have hlim : Tendsto (fun R => 4 * K * (R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖))
      atTop (𝓝 0) := by simpa using hShellFlux.const_mul (4 * K)
  have h0 : ‖∫ x, cutoffDiv F x‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.2 ⟨max R₀ 1, hbound⟩)
  exact norm_le_zero_iff.1 h0


private lemma contDiff_cross {A B : R3 → Fin 3 → ℂ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (fun y => A y ⨯₃ B y) := by
  have hA' : ∀ i, ContDiff ℝ 1 (fun y => A y i) := fun i => contDiff_pi.1 hA i
  have hB' : ∀ i, ContDiff ℝ 1 (fun y => B y i) := fun i => contDiff_pi.1 hB i
  have hA0 := hA' 0; have hA1 := hA' 1; have hA2 := hA' 2
  have hB0 := hB' 0; have hB1 := hB' 1; have hB2 := hB' 2
  refine contDiff_pi.2 fun j => ?_
  fin_cases j <;> simp only [cross_apply] <;> simp <;> fun_prop

private lemma continuousAt_cross {A B : R3 → Fin 3 → ℂ} {x : R3} (hA : ContinuousAt A x)
    (hB : ContinuousAt B x) : ContinuousAt (fun y => A y ⨯₃ B y) x := by
  have hA' : ∀ i, ContinuousAt (fun y => A y i) x := fun i => continuousAt_pi.1 hA i
  have hB' : ∀ i, ContinuousAt (fun y => B y i) x := fun i => continuousAt_pi.1 hB i
  have hA0 := hA' 0; have hA1 := hA' 1; have hA2 := hA' 2
  have hB0 := hB' 0; have hB1 := hB' 1; have hB2 := hB' 2
  refine continuousAt_pi.2 fun j => ?_
  fin_cases j <;> simp only [cross_apply] <;> simp <;> fun_prop

private lemma ne_zero_of_mem_radialShell {R : ℝ} (hR : 0 < R) {x : R3} (hx : x ∈ radialShell R) :
    x ≠ 0 := by
  intro h; have h1 := hx.1; rw [h, norm_zero] at h1; linarith

private lemma continuousOn_norm_sq_residual {R : ℝ} (hR : 0 < R) (a b : ℂ) {E H : R3 → Fin 3 → ℂ}
    (hE : Continuous E) (hH : Continuous H) :
    ContinuousOn (fun x => ‖silverMuellerResidual a b E H x‖ ^ 2) (radialShell R) := by
  intro x hx
  have hn := continuousAt_radialUnitC (ne_zero_of_mem_radialShell hR hx)
  have hc : ContinuousAt (silverMuellerResidual a b E H) x := by
    have h1 : ContinuousAt (fun y => a • E y) x := hE.continuousAt.const_smul a
    have h2 : ContinuousAt (fun y => b • (H y ⨯₃ radialUnitC y)) x :=
      (continuousAt_cross hH.continuousAt hn).const_smul b
    exact h1.sub h2
  exact (hc.norm.pow 2).continuousWithinAt

private lemma mul_le_young {t u v : ℝ} (ht : 0 < t) : u * v ≤ t / 2 * u ^ 2 + 1 / (2 * t) * v ^ 2 := by
  have h := sq_nonneg (t * u - v)
  have key : t / 2 * u ^ 2 + 1 / (2 * t) * v ^ 2 - u * v = (t * u - v) ^ 2 / (2 * t) := by
    field_simp; ring
  have : 0 ≤ (t * u - v) ^ 2 / (2 * t) := div_nonneg h (by positivity)
  linarith

private lemma shell_integral_nonneg (R : ℝ) (g : R3 → ℝ) (hg : ∀ x, 0 ≤ g x) (hR : 0 ≤ R) :
    0 ≤ R⁻¹ * ∫ x in radialShell R, g x :=
  mul_nonneg (inv_nonneg.2 hR) (setIntegral_nonneg (measurableSet_radialShell R) fun x _ => hg x)

/-- EL-45 · Lorentz reciprocity under the shell-averaged Silver–Müller condition. If the local
reciprocity identity `∇ · (E₁ × H₂ − E₂ × H₁) = E₂ · J₁ − E₁ · J₂` holds everywhere (EL-22.2), the
fields are `C¹`, the sources have compact support, both residuals `rᵢ = a Eᵢ − b (Hᵢ × x̂)` (with
`b ≠ 0`) satisfy `R⁻¹ ∫_{shell R} ‖rᵢ‖² → 0`, and the electric fields obey the shell energy bound
`R⁻¹ ∫_{shell R} ‖Eᵢ‖² ≤ C` for large `R`, then `∫ (E₁ · J₂ − E₂ · J₁) = 0`. -/
theorem lorentz_reciprocity_silver_mueller (a b : ℂ) (hb : b ≠ 0)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hLocal : ∀ x, cutoffDiv (reciprocityFluxSM E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x)
    (hSM₁ : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2)
      atTop (𝓝 0))
    (hSM₂ : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2)
      atTop (𝓝 0))
    (C : ℝ)
    (hEnergy₁ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₁ x‖ ^ 2 ≤ C)
    (hEnergy₂ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₂ x‖ ^ 2 ≤ C) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 := by
  set F := reciprocityFluxSM E₁ H₁ E₂ H₂ with hFdef
  have hF : ContDiff ℝ 1 F := (contDiff_cross hE₁ hH₂).sub (contDiff_cross hE₂ hH₁)
  have hDivEq : cutoffDiv F = fun x => E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x := funext hLocal
  have hDivSupport : HasCompactSupport (cutoffDiv F) := by
    rw [hDivEq]
    refine HasCompactSupport.sub (hJ₁.mono fun x hx => ?_) (hJ₂.mono fun x hx => ?_)
    · rw [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
    · rw [Function.mem_support] at hx ⊢; contrapose hx; simp [hx]
  -- the shell-averaged radial flux tends to zero
  set c : ℝ := 3 / ‖b‖ with hc
  have hcpos : 0 < c := div_pos (by norm_num) (norm_pos_iff.2 hb)
  set A : ℝ → ℝ := fun R => (R⁻¹ * ∫ x in radialShell R, ‖E₁ x‖ ^ 2) +
    R⁻¹ * ∫ x in radialShell R, ‖E₂ x‖ ^ 2 with hA
  set B : ℝ → ℝ := fun R => (R⁻¹ * ∫ x in radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2) +
    R⁻¹ * ∫ x in radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2 with hB
  have hBlim : Tendsto B atTop (𝓝 0) := by simpa using hSM₁.add hSM₂
  have hpt : ∀ {R t : ℝ}, 0 < R → 0 < t →
      R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖ ≤ c * (t / 2 * A R + 1 / (2 * t) * B R) := by
    intro R t hR ht
    have hcont : ∀ E : R3 → Fin 3 → ℂ, ContDiff ℝ 1 E →
        IntegrableOn (fun x => ‖E x‖ ^ 2) (radialShell R) := fun E hE =>
      ((hE.continuous.norm.pow 2).continuousOn).integrableOn_compact (isCompact_radialShell R)
    have i1 := hcont E₁ hE₁
    have i2 := hcont E₂ hE₂
    have i3 := (continuousOn_norm_sq_residual hR a b hE₁.continuous hH₁.continuous).integrableOn_compact
      (isCompact_radialShell R) (μ := volume)
    have i4 := (continuousOn_norm_sq_residual hR a b hE₂.continuous hH₂.continuous).integrableOn_compact
      (isCompact_radialShell R) (μ := volume)
    have iF := (continuousOn_radial_dot hR hF.continuous).integrableOn_compact
      (isCompact_radialShell R) (μ := volume)
    have hle : ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖ ≤
        ∫ x in radialShell R, c * (t / 2 * (‖E₁ x‖ ^ 2 + ‖E₂ x‖ ^ 2) + 1 / (2 * t) *
          (‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2 + ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2)) := by
      refine setIntegral_mono_on iF (((i1.add i2).const_mul _).add ((i3.add i4).const_mul _)
        |>.const_mul c) (measurableSet_radialShell R) fun x _ => ?_
      have hbd := silverMueller_flux_bound a b (radialUnitC x) (E₁ x) (H₁ x) (E₂ x) (H₂ x)
      have hbpos : 0 < ‖b‖ := norm_pos_iff.2 hb
      have y1 := mul_le_young (u := ‖E₂ x‖) (v := ‖silverMuellerResidual a b E₁ H₁ x‖) ht
      have y2 := mul_le_young (u := ‖E₁ x‖) (v := ‖silverMuellerResidual a b E₂ H₂ x‖) ht
      have h1 : ‖radialUnitC x ⬝ᵥ F x‖ ≤ c * (‖E₂ x‖ * ‖silverMuellerResidual a b E₁ H₁ x‖ +
          ‖E₁ x‖ * ‖silverMuellerResidual a b E₂ H₂ x‖) := by
        rw [hc, div_mul_eq_mul_div, le_div_iff₀ hbpos, mul_comm]
        exact hbd
      calc ‖radialUnitC x ⬝ᵥ F x‖ ≤ _ := h1
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hcpos.le
          linarith
    have hEq : ∫ x in radialShell R, c * (t / 2 * (‖E₁ x‖ ^ 2 + ‖E₂ x‖ ^ 2) + 1 / (2 * t) *
          (‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2 + ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2)) =
        c * (t / 2 * ((∫ x in radialShell R, ‖E₁ x‖ ^ 2) + ∫ x in radialShell R, ‖E₂ x‖ ^ 2) +
          1 / (2 * t) * ((∫ x in radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2) +
            ∫ x in radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2)) := by
      have j1 : IntegrableOn (fun x => t / 2 * (‖E₁ x‖ ^ 2 + ‖E₂ x‖ ^ 2)) (radialShell R) :=
        (i1.add i2).const_mul _
      have j2 : IntegrableOn (fun x => 1 / (2 * t) * (‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2 +
          ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2)) (radialShell R) := (i3.add i4).const_mul _
      rw [integral_const_mul, integral_add j1 j2, integral_const_mul, integral_const_mul,
        integral_add i1 i2, integral_add i3 i4]
    have hRinv : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
    calc R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖
        ≤ R⁻¹ * (c * (t / 2 * ((∫ x in radialShell R, ‖E₁ x‖ ^ 2) + ∫ x in radialShell R, ‖E₂ x‖ ^ 2) +
          1 / (2 * t) * ((∫ x in radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ^ 2) +
            ∫ x in radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ^ 2))) := by
          rw [← hEq]; exact mul_le_mul_of_nonneg_left hle hRinv
      _ = c * (t / 2 * A R + 1 / (2 * t) * B R) := by simp only [hA, hB]; ring
  have hShell : Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖radialUnitC x ⬝ᵥ F x‖)
      atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun l hl => ?_, fun ε hε => ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact lt_of_lt_of_le hl (shell_integral_nonneg R _ (fun x => norm_nonneg _) hR)
    · set t : ℝ := ε / (4 * c * (|C| + 1)) with ht
      have htpos : 0 < t := by positivity
      have hBsmall : ∀ᶠ R in atTop, B R < ε * t / c :=
        (tendsto_order.1 hBlim).2 _ (by positivity)
      filter_upwards [hBsmall, hEnergy₁, hEnergy₂, eventually_gt_atTop (0 : ℝ)]
        with R hBR hE1 hE2 hR
      have hAR : A R ≤ 2 * C := by simp only [hA]; linarith
      have hB0 : 0 ≤ B R := by
        simp only [hB]
        exact add_nonneg (shell_integral_nonneg R _ (fun x => by positivity) hR.le)
          (shell_integral_nonneg R _ (fun x => by positivity) hR.le)
      have hmain := hpt hR htpos
      have e1 : c * (t / 2 * A R) ≤ ε / 4 := by
        calc c * (t / 2 * A R) ≤ c * (t / 2 * (2 * C)) := by gcongr
          _ ≤ c * t * (|C| + 1) := by
              have : C ≤ |C| + 1 := by linarith [le_abs_self C]
              have : 0 ≤ c * t := by positivity
              nlinarith
          _ = ε / 4 := by rw [ht]; field_simp
      have e2 : c * (1 / (2 * t) * B R) < ε / 2 := by
        calc c * (1 / (2 * t) * B R) < c * (1 / (2 * t) * (ε * t / c)) := by gcongr
          _ = ε / 2 := by field_simp
      calc _ ≤ c * (t / 2 * A R + 1 / (2 * t) * B R) := hmain
        _ = c * (t / 2 * A R) + c * (1 / (2 * t) * B R) := by ring
        _ < ε := by linarith
  have hzero := integral_div_eq_zero_of_shell_flux F hF hDivSupport hShell
  rw [hDivEq] at hzero
  have : (fun x => E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = fun x => -(E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x) := by
    funext x; ring
  rw [this, integral_neg, hzero, neg_zero]

/-- The pointwise Silver–Müller condition implies the shell-averaged `L²` form: if a
field `r` obeys `‖r x‖ ≤ δ R / R` on the shell of radius `R` for large `R`, with `δ R → 0`, then
`R⁻¹ ∫_{shell R} ‖r‖² → 0`. -/
theorem shell_sq_tendsto_zero_of_pointwise (r : R3 → Fin 3 → ℂ) (δ : ℝ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hPointwise : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖r x‖ ≤ δ R / R) :
    Tendsto (fun R => R⁻¹ * ∫ x in radialShell R, ‖r x‖ ^ 2) atTop (𝓝 0) := by
  set V : ℝ := (volume : Measure R3).real (Metric.ball 0 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hlim : Tendsto (fun R => 8 * V * δ R ^ 2) atTop (𝓝 0) := by
    simpa using ((hδ.pow 2).const_mul (8 * V))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact shell_integral_nonneg R _ (fun x => by positivity) hR
  · filter_upwards [hPointwise, eventually_gt_atTop (0 : ℝ)] with R hpt hR
    have hsub : radialShell R ⊆ Metric.closedBall (0 : R3) (2 * R) :=
      fun x hx => mem_closedBall_zero_iff.2 hx.2
    have hfin : (volume : Measure R3) (radialShell R) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
    have hvol : (volume : Measure R3).real (radialShell R) ≤ (2 * R) ^ 3 * V := by
      calc (volume : Measure R3).real (radialShell R)
          ≤ (volume : Measure R3).real (Metric.closedBall (0 : R3) (2 * R)) :=
            measureReal_mono hsub measure_closedBall_lt_top.ne
        _ = (2 * R) ^ 3 * V := by
            rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
    have hint : ∫ x in radialShell R, ‖r x‖ ^ 2 ≤ (δ R / R) ^ 2 *
        (volume : Measure R3).real (radialShell R) := by
      refine le_trans (Real.le_norm_self _) (norm_setIntegral_le_of_norm_le_const hfin fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2
    have hRinv : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
    calc R⁻¹ * ∫ x in radialShell R, ‖r x‖ ^ 2
        ≤ R⁻¹ * ((δ R / R) ^ 2 * ((2 * R) ^ 3 * V)) := by
          gcongr
          exact le_trans hint (mul_le_mul_of_nonneg_left hvol (by positivity))
      _ = 8 * V * δ R ^ 2 := by field_simp; ring

/-- EL-45 · Lorentz reciprocity under the pointwise Silver–Müller condition
`‖rᵢ(x)‖ ≤ δ(R)/R` on the shell of radius `R`, `δ(R) → 0`, together with the shell energy bound. -/
theorem lorentz_reciprocity_silver_mueller_pointwise (a b : ℂ) (hb : b ≠ 0)
    (E₁ H₁ J₁ E₂ H₂ J₂ : R3 → Fin 3 → ℂ)
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hJ₁ : HasCompactSupport J₁) (hJ₂ : HasCompactSupport J₂)
    (hLocal : ∀ x, cutoffDiv (reciprocityFluxSM E₁ H₁ E₂ H₂) x = E₂ x ⬝ᵥ J₁ x - E₁ x ⬝ᵥ J₂ x)
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hSM₁ : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖silverMuellerResidual a b E₁ H₁ x‖ ≤ δ R / R)
    (hSM₂ : ∀ᶠ R in atTop, ∀ x ∈ radialShell R, ‖silverMuellerResidual a b E₂ H₂ x‖ ≤ δ R / R)
    (C : ℝ)
    (hEnergy₁ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₁ x‖ ^ 2 ≤ C)
    (hEnergy₂ : ∀ᶠ R in atTop, R⁻¹ * ∫ x in radialShell R, ‖E₂ x‖ ^ 2 ≤ C) :
    ∫ x, (E₁ x ⬝ᵥ J₂ x - E₂ x ⬝ᵥ J₁ x) = 0 :=
  lorentz_reciprocity_silver_mueller a b hb E₁ H₁ J₁ E₂ H₂ J₂ hE₁ hH₁ hE₂ hH₂ hJ₁ hJ₂ hLocal
    (shell_sq_tendsto_zero_of_pointwise _ δ hδ hSM₁) (shell_sq_tendsto_zero_of_pointwise _ δ hδ hSM₂)
    C hEnergy₁ hEnergy₂

end Coelestis.Electromagnetism
