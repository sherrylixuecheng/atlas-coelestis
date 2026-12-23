import Coelestis.Electromagnetism.RadiationFluxCancellation

/-!
# EL-45 · Reciprocity from the Silver–Müller residual and Poynting flux

Use the magnetic field and the Silver–Müller residual scaled by the radius
on an enclosing sphere. Positive real impedance makes the real outgoing
Poynting flux control the angular integral of the magnetic field norm.
A residual that tends uniformly to zero then eliminates the reciprocity
boundary term. The spherical boundary-to-source identity and bounded
outward Poynting integrals are supplied at the level of surface balances.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Filter MeasureTheory Matrix
open scoped Topology BigOperators

/-- The scaled radial Poynting flux, omitting the conventional factor of one half. -/
noncomputable def silverMuellerPower (Z : ℝ) (R B : Fin 3 → ℂ) : ℝ :=
  ∑ j, (Z * ‖B j‖ ^ 2 + (R j * star (B j)).re)

/-- Inserting the Silver–Müller residual recovers the radial Poynting flux. -/
theorem silver_mueller_power_eq (Z : ℝ) (n A B : Fin 3 → ℂ) :
    silverMuellerPower Z (n ⨯₃ A - (Z : ℂ) • B) B =
      ((n ⨯₃ A) ⬝ᵥ (fun j => star (B j))).re := by
  let V := n ⨯₃ A
  change silverMuellerPower Z (V - (Z : ℂ) • B) B = (V ⬝ᵥ (fun j => star (B j))).re
  have hterm (j : Fin 3) : Z * ‖B j‖ ^ 2 +
      (((V - (Z : ℂ) • B) j) * star (B j)).re = (V j * star (B j)).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  unfold silverMuellerPower dotProduct
  simp only [Complex.re_sum]
  exact Finset.sum_congr rfl (fun j _ => hterm j)

private theorem silver_mueller_pointwise_bound (Z : ℝ) (hZ : 0 < Z)
    (R B : Fin 3 → ℂ) (hR : ∀ j, ‖R j‖ ≤ 1) :
    Z * (∑ j, ‖B j‖) ≤ 2 * silverMuellerPower Z R B + 3 * (Z + Z⁻¹) := by
  have hterm (j : Fin 3) : Z * ‖B j‖ ≤
      2 * (Z * ‖B j‖ ^ 2 + (R j * star (B j)).re) + (Z + Z⁻¹) := by
    let b := ‖B j‖
    let p := (R j * star (B j)).re
    have hb : 0 ≤ b := norm_nonneg _
    have hRe : -b ≤ p := by
      have hnorm : ‖R j * star (B j)‖ ≤ b := by
        rw [norm_mul, norm_star]
        exact mul_le_of_le_one_left hb (hR j)
      exact (neg_le_neg hnorm).trans ((abs_le.mp (Complex.abs_re_le_norm _)).1)
    have hYoung : 2 * b ≤ Z * b ^ 2 + Z⁻¹ := by
      apply (le_of_mul_le_mul_left · hZ)
      have hInv : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ.ne'
      nlinarith only [sq_nonneg (Z * b - 1), hInv]
    have hquad : b ≤ b ^ 2 + 1 := by nlinarith [sq_nonneg (b - 1 / 2)]
    have hh := mul_le_mul_of_nonneg_left hquad hZ.le
    change Z * b ≤ 2 * (Z * b ^ 2 + p) + (Z + Z⁻¹)
    linarith
  calc
    _ = ∑ j : Fin 3, Z * ‖B j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin 3, (2 * (Z * ‖B j‖ ^ 2 + (R j * star (B j)).re) + (Z + Z⁻¹)) :=
      Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by
      rw [silverMuellerPower, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ]
      norm_num [nsmul_eq_mul]
      ring

/-- An upper bound on the total outward real power controls the angular
integral of the component norms, without a uniform pointwise field bound. -/
theorem silver_mueller_magnetic_integral_bound
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (Z : ℝ) (hZ : 0 < Z) (R B : S → Fin 3 → ℂ) (P : ℝ)
    (hR : ∀ s j, ‖R s j‖ ≤ 1)
    (hB : Integrable (fun s => ∑ j, ‖B s j‖) μ)
    (hpower : Integrable (fun s => silverMuellerPower Z (R s) (B s)) μ)
    (hP : (∫ s, silverMuellerPower Z (R s) (B s) ∂μ) ≤ P) :
    (∫ s, ∑ j, ‖B s j‖ ∂μ) ≤ (2 * P + 3 * (Z + Z⁻¹)) / Z := by
  apply (le_div_iff₀ hZ).mpr
  have H := integral_mono (hB.const_mul Z)
    ((hpower.const_mul 2).add (integrable_const (3 * (Z + Z⁻¹))))
    (fun s => silver_mueller_pointwise_bound Z hZ (R s) (B s) (hR s))
  rw [integral_const_mul, integral_add' (hpower.const_mul 2) (integrable_const _),
    integral_const_mul] at H
  simp [Measure.real] at H
  linarith

/-- The spherical Lorentz source pairing vanishes under the uniform
Silver–Müller condition and bounded outgoing real power. The boundary
identity uses scaled phasors and angular measure of mass one. -/
theorem lorentz_reciprocity_of_silver_mueller_power
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (Z : ℝ) (hZ : 0 < Z) (n : S → Fin 3 → ℂ)
    (A₁ B₁ A₂ B₂ : ℝ → S → Fin 3 → ℂ)
    (η : ℝ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (P : ℝ) (source : ℂ)
    (hRad : ∀ᶠ r in atTop, ∀ s j,
      ‖(n s ⨯₃ A₁ r s - (Z : ℂ) • B₁ r s) j‖ ≤ η r ∧
      ‖(n s ⨯₃ A₂ r s - (Z : ℂ) • B₂ r s) j‖ ≤ η r)
    (hNormInt : ∀ᶠ r in atTop, Integrable (fun s => ∑ j, ‖B₁ r s j‖) μ ∧
      Integrable (fun s => ∑ j, ‖B₂ r s j‖) μ)
    (hPower : ∀ᶠ r in atTop,
      let F₁ := fun s => ((n s ⨯₃ A₁ r s) ⬝ᵥ (fun j => star (B₁ r s j))).re
      let F₂ := fun s => ((n s ⨯₃ A₂ r s) ⬝ᵥ (fun j => star (B₂ r s j))).re
      Integrable F₁ μ ∧ Integrable F₂ μ ∧ (∫ s, F₁ s ∂μ) ≤ P ∧ (∫ s, F₂ s ∂μ) ≤ P)
    (hBoundary : ∀ᶠ r in atTop, source = ∫ s,
      n s ⬝ᵥ (A₁ r s ⨯₃ B₂ r s - A₂ r s ⨯₃ B₁ r s) ∂μ) :
    source = 0 := by
  let C := (2 * P + 3 * (Z + Z⁻¹)) / Z
  have hηSmall : ∀ᶠ r in atTop, η r < 1 := hη.eventually (eventually_lt_nhds one_pos)
  have hb : ∀ᶠ r in atTop, ‖source‖ ≤ η r * (2 * C) := by
    filter_upwards [hRad, hNormInt, hPower, hBoundary, hηSmall] with r hR hB hP hbd hη1
    let R₁ := fun s => n s ⨯₃ A₁ r s - (Z : ℂ) • B₁ r s
    let R₂ := fun s => n s ⨯₃ A₂ r s - (Z : ℂ) • B₂ r s
    let M₁ := fun s => ∑ j, ‖B₁ r s j‖
    let M₂ := fun s => ∑ j, ‖B₂ r s j‖
    have hL₁ : (∫ s, M₁ s ∂μ) ≤ C := by
      apply silver_mueller_magnetic_integral_bound μ Z hZ R₁ (B₁ r) P
        (fun s j => ((hR s j).1.trans hη1.le)) hB.1
      · simpa only [R₁, silver_mueller_power_eq] using hP.1
      · simpa only [R₁, silver_mueller_power_eq] using hP.2.2.1
    have hL₂ : (∫ s, M₂ s ∂μ) ≤ C := by
      apply silver_mueller_magnetic_integral_bound μ Z hZ R₂ (B₂ r) P
        (fun s j => ((hR s j).2.trans hη1.le)) hB.2
      · simpa only [R₂, silver_mueller_power_eq] using hP.2.1
      · simpa only [R₂, silver_mueller_power_eq] using hP.2.2.2
    have hη0 : 0 ≤ η r := by
      obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure μ
      exact (norm_nonneg _).trans (hR s 0).1
    have hdot (R B : Fin 3 → ℂ) (hR' : ∀ j, ‖R j‖ ≤ η r) :
        ‖R ⬝ᵥ B‖ ≤ η r * ∑ j, ‖B j‖ := by
      unfold dotProduct
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hR' j) (norm_nonneg _))
    rw [hbd]
    refine (norm_integral_le_of_norm_le ((hB.1.add hB.2).const_mul (η r))
      (Eventually.of_forall fun s => ?_)).trans ?_
    · rw [reciprocity_radiation_cancellation (n s) (A₁ r s) (B₁ r s) (A₂ r s) (B₂ r s) (Z : ℂ)]
      dsimp only [Pi.add_apply]
      exact (norm_sub_le _ _).trans (by
        have hu := hdot (R₁ s) (B₂ r s) (fun j => (hR s j).1)
        have hv := hdot (R₂ s) (B₁ r s) (fun j => (hR s j).2)
        change _ ≤ η r * (M₁ s + M₂ s)
        linarith)
    · rw [integral_const_mul, integral_add' hB.1 hB.2]
      exact mul_le_mul_of_nonneg_left (by linarith) hη0
  have hlim : Tendsto (fun r => η r * (2 * C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hη.mul_const (2 * C)
  exact norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hb) (norm_nonneg _))

end Coelestis.Electromagnetism
