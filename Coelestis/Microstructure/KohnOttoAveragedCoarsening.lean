import Mathlib

/-!
# MK-15 · Constant-mobility scalar coarsening estimate

Work on [0,T] with differentiable real histories for positive energy E and
length L, normalized interpolation E L ≥ 1, and dissipation (L')² ≤ -E'.
Let A be the primitive of E² with A(0)=0. The square
(E - λ L'/E)² gives a weighted endpoint estimate with the primitive of
-E'/E², avoiding a change of variables by E. Combining the large- and
small-displacement branches yields (A(T)+L(0))³ ≥ L(0)³ + 3T/16.
Thus for T ≥ (128/3)L(0)³ the integrated squared energy has cubic lower
bound A(T)³ ≥ 3T/128, which gives the time-averaged RMS exponent -1/3.
Scalar part of Kohn–Otto (2002), Lemma 3 with θ=1, r=2.
The spatial interpolation and dissipation inequalities are inputs; the spatial
Cahn–Hilliard estimates and the extension to weak solutions are not formalized.

Local proof author: GPT-6.2 Sol medium.
-/
set_option autoImplicit false

namespace Coelestis.Microstructure

private theorem kohnOtto_monotone {T : ℝ} {f df : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (df t) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 ≤ df t) : MonotoneOn f (Set.Icc 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have hm := interior_subset ht
    rw [(hd t hm).deriv]
    exact hpos t hm

/-- Integrated squared energy bound from the normalized scalar dissipation and interpolation. -/
theorem kohnOtto_integrated_energy_cube {T : ℝ} (hT : 0 ≤ T)
    (E L A e l : ℝ → ℝ)
    (hE : ∀ t ∈ Set.Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Set.Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Set.Icc 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (e t) t)
    (hLd : ∀ t ∈ Set.Icc 0 T, HasDerivAt L (l t) t)
    (hAd : ∀ t ∈ Set.Icc 0 T, HasDerivAt A (E t ^ 2) t)
    (hA₀ : A 0 = 0) :
    L 0 ^ 3 + 3 * T / 16 ≤ (A T + L 0) ^ 3 := by
  have hzero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hL₀ : 0 < L 0 := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (hE 0 hzero).le hn
    linarith [hinterp 0 hzero]
  have hAmono := kohnOtto_monotone hAd (fun t _ => sq_nonneg (E t))
  have hweighted (weight t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      2 * weight * (L t - L 0) ≤
        A t + weight ^ 2 * ((E t)⁻¹ - (E 0)⁻¹) := by
    have hm : MonotoneOn (fun s => A s + weight ^ 2 * (E s)⁻¹ - 2 * weight * L s)
        (Set.Icc 0 T) := by
      apply kohnOtto_monotone
        (df := fun s => E s ^ 2 + weight ^ 2 * (-e s / E s ^ 2) - 2 * weight * l s)
      · intro s hs
        exact ((hAd s hs).add (((hEd s hs).inv (hE s hs).ne').const_mul (weight ^ 2))).sub
          ((hLd s hs).const_mul (2 * weight))
      · intro s hs
        have hbound : l s ^ 2 ≤ -e s := hdiss s hs
        have hcoeff : 0 ≤ weight ^ 2 / E s ^ 2 := by positivity
        have hscaled := mul_nonneg hcoeff (sub_nonneg.mpr hbound)
        have hsquare := sq_nonneg (E s - weight * l s / E s)
        have hcalc : (E s - weight * l s / E s) ^ 2 +
            (weight ^ 2 / E s ^ 2) * (-e s - l s ^ 2) =
            E s ^ 2 + weight ^ 2 * (-e s / E s ^ 2) - 2 * weight * l s := by
          field_simp [(hE s hs).ne']
          <;> ring
        rw [← hcalc]
        exact add_nonneg hsquare hscaled
    have hb := hm hzero ht ht.1
    dsimp only at hb
    linarith
  have hAE (t : ℝ) (ht : t ∈ Set.Icc 0 T) : (1 / 4 : ℝ) ≤ (A t + L 0) * E t := by
    have hAt : 0 ≤ A t := by simpa [hA₀] using hAmono hzero ht ht.1
    have hprod := hinterp t ht
    by_cases hL : L t ≤ 2 * L 0
    · have hle := mul_le_mul_of_nonneg_left hL (hE t ht).le
      nlinarith [mul_nonneg hAt (hE t ht).le]
    · let d := L t - L 0
      have hlarge := hweighted (E t * d) t ht
      have hdrop : (E t)⁻¹ - (E 0)⁻¹ ≤ (E t)⁻¹ := by
        linarith [inv_nonneg.mpr (hE 0 hzero).le]
      have hext := mul_le_mul_of_nonneg_left hdrop (sq_nonneg (E t * d))
      have hcancel : (E t * d) ^ 2 * (E t)⁻¹ = E t * d ^ 2 := by
        field_simp [(hE t ht).ne']
        <;> ring
      rw [hcancel] at hext
      change 2 * (E t * d) * d ≤ _ at hlarge
      have hAd' : E t * d ^ 2 ≤ A t := by nlinarith
      have hd : (1 / 2 : ℝ) ≤ E t * d := by
        have hhalf : L t ≤ 2 * d := by dsimp [d]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hhalf (hE t ht).le]
      have hsq : (1 / 4 : ℝ) ≤ (E t * d) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (by linarith : 0 ≤ E t * d + 1 / 2)]
      have hbound := mul_le_mul_of_nonneg_right hAd' (hE t ht).le
      nlinarith [mul_nonneg hL₀.le (hE t ht).le]
  have hmono : MonotoneOn (fun t => (A t + L 0) ^ 3 - 3 / 16 * t) (Set.Icc 0 T) := by
    apply kohnOtto_monotone
      (df := fun t => 3 * (A t + L 0) ^ 2 * E t ^ 2 - 3 / 16)
    · intro t ht
      simpa using (((hAd t ht).add_const (L 0)).fun_pow 3).fun_sub
        ((hasDerivAt_id t).const_mul (3 / 16 : ℝ))
    · intro t ht
      have hp := hAE t ht
      have hs := mul_nonneg (sub_nonneg.mpr hp)
        (by linarith : 0 ≤ (A t + L 0) * E t + 1 / 4)
      nlinarith only [hs]
  have hbound := hmono hzero (show T ∈ Set.Icc 0 T from ⟨hT, le_rfl⟩) hT
  dsimp only at hbound
  rw [hA₀, zero_add, mul_zero, sub_zero] at hbound
  linarith

/-- For long observation times the initial-length offset is absorbed into the estimate. -/
theorem kohnOtto_integrated_energy_long_time {A₁ L₀ T : ℝ}
    (hL₀ : 0 ≤ L₀) (hA : 0 ≤ A₁)
    (hlong : 128 * L₀ ^ 3 ≤ 3 * T)
    (hcube : L₀ ^ 3 + 3 * T / 16 ≤ (A₁ + L₀) ^ 3) :
    3 * T / 128 ≤ A₁ ^ 3 := by
  have horder : L₀ ≤ A₁ := by
    by_contra! hn
    have h0 : 0 ≤ A₁ + L₀ := add_nonneg hA hL₀
    have hcube' : (A₁ + L₀) ^ 3 < (2 * L₀) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) h0 (by norm_num)
    rw [show (2 * L₀) ^ 3 = 8 * L₀ ^ 3 by ring] at hcube'
    linarith only [hcube, hcube', hlong, pow_nonneg hL₀ 3]
  have hbound : (A₁ + L₀) ^ 3 ≤ (2 * A₁) ^ 3 :=
    pow_le_pow_left₀ (add_nonneg hA hL₀) (by linarith) 3
  nlinarith [pow_nonneg hL₀ 3]

/-- The long-time estimate expressed directly in terms of the time integral of E². -/
theorem kohnOtto_time_integral_sq {T : ℝ} (hT : 0 ≤ T)
    (E L e l : ℝ → ℝ) (hEc : Continuous E)
    (hE : ∀ t ∈ Set.Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Set.Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Set.Icc 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (e t) t)
    (hLd : ∀ t ∈ Set.Icc 0 T, HasDerivAt L (l t) t)
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) ^ 3 := by
  let A := fun t => ∫ s in (0 : ℝ)..t, E s ^ 2
  have hL₀ : 0 ≤ L 0 := by
    have hzero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (hE 0 hzero).le hn.le
    linarith [hinterp 0 hzero]
  have hA : 0 ≤ A T :=
    intervalIntegral.integral_nonneg_of_forall hT (fun t => sq_nonneg (E t))
  have hAd (t : ℝ) (_ht : t ∈ Set.Icc 0 T) : HasDerivAt A (E t ^ 2) t := by
    have hcont := hEc.pow 2
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hcont.continuousAt
  have hA₀ : A 0 = 0 := by simp [A]
  exact kohnOtto_integrated_energy_long_time hL₀ hA hlong
    (kohnOtto_integrated_energy_cube hT E L A e l hE hinterp hdiss hEd hLd hAd hA₀)

end Coelestis.Microstructure
