import Coelestis.Plasma.PenroseWaterbagMixture

/-!
# Imaginary-axis roots of symmetric multi-band waterbags (PL-13)

For finitely many symmetric two-band waterbags of nonnegative height with
positive inner edges, each individual susceptibility at a positive imaginary
phase speed is below its zero-speed value whenever its height is positive.
Combining the deficit with the previously proved existence implication gives
an exact threshold for imaginary-axis roots. A central band adds a negative
response that can decay faster than the outer-band response. A three-band
example then has two distinct positive imaginary roots despite a negative
zero-speed susceptibility. Here all responses use sums of velocity jumps.
Off-axis roots and a Nyquist criterion for smooth profiles are outside scope.

Catalogue parent: PL-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The sum of the zero-speed susceptibilities is the exact threshold for
purely imaginary growing roots of the specified nonnegative two-band mixture. -/
theorem penrose_waterbag_mixture_imaginary_iff {ι : Type*} [Fintype ι]
    (a b h : ι → ℝ) (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hh : ∀ i, 0 ≤ h i)
    (hbound : ∀ i, b i ≤ B) :
    (∃ η : ℝ, 0 < η ∧
      (∑ i, waterbagDielectricResponse (a i) (b i) (h i) ((η : ℂ) * Complex.I)) =
        (k : ℂ) ^ 2) ↔ k ^ 2 < ∑ i, 2 * h i * (1 / a i - 1 / b i) := by
  have hb (i : ι) : 0 < b i := (ha i).trans (hab i)
  constructor
  · rintro ⟨η, hη, hRoot⟩
    simp_rw [fun i ↦ waterbag_response_imaginary (a i) (b i) (h i) η (ha i) (hb i)] at hRoot
    rw [← Complex.ofReal_sum, ← Complex.ofReal_pow] at hRoot
    have hRootReal : (∑ i, waterbagSusceptibility (a i) (b i) (h i) η) = k ^ 2 :=
      Complex.ofReal_injective hRoot
    have hPosHeight : ∃ i, 0 < h i := by
      by_contra! hNoHeight
      have hZero (i : ι) : h i = 0 := le_antisymm (hNoHeight i) (hh i)
      simp [waterbagSusceptibility, hZero] at hRootReal
      exact (pow_ne_zero 2 hk.ne') hRootReal.symm
    have hLoss (v : ℝ) (hv : 0 < v) :
        η ^ 2 * (1 / (v * (v ^ 2 + η ^ 2))) = 1 / v - v / (v ^ 2 + η ^ 2) := by
      have hDen : 0 < v ^ 2 + η ^ 2 := by positivity
      field_simp [hv.ne', hDen.ne']; ring
    have hStrict (i : ι) :
        a i / ((a i) ^ 2 + η ^ 2) - b i / ((b i) ^ 2 + η ^ 2) <
          1 / a i - 1 / b i := by
      have hOrdered : a i * ((a i) ^ 2 + η ^ 2) < b i * ((b i) ^ 2 + η ^ 2) := by
        have hSq : (a i) ^ 2 < (b i) ^ 2 :=
          pow_lt_pow_left₀ (hab i) (ha i).le (by decide)
        exact mul_lt_mul'' (hab i) (by linarith only [hSq]) (ha i).le (by positivity)
      have hDenA : 0 < a i * ((a i) ^ 2 + η ^ 2) :=
        mul_pos (ha i) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) (sq_nonneg _))
      have hInv := one_div_lt_one_div_of_lt hDenA hOrdered
      have hScaled := mul_lt_mul_of_pos_left hInv (sq_pos_of_pos hη)
      rw [hLoss _ (hb i), hLoss _ (ha i)] at hScaled
      linarith
    rw [← hRootReal]
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hStrict i).le (mul_nonneg (by norm_num) (hh i))
    · obtain ⟨j, hj⟩ := hPosHeight
      exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hStrict j) (mul_pos (by norm_num) hj)⟩
  · intro hThreshold
    obtain ⟨η, hη, _, hRoot⟩ :=
      penrose_waterbag_mixture_growing_mode a b h B k hB hk ha hab hh hbound hThreshold
    exact ⟨η, hη, hRoot⟩

/-- Complex response of height 1 on [−1,1] and height 4 on [−8,−4] and [4,8]. -/
noncomputable def penroseThreeBandResponse (z : ℂ) : ℂ :=
  (1 / (-(1 : ℂ) - z) - 1 / ((1 : ℂ) - z)) + waterbagDielectricResponse 4 8 4 z

/-- A central band can screen the zero-speed response while allowing two
distinct positive imaginary roots at wavenumber 1/2. -/
theorem penrose_three_band_two_imaginary_roots :
    penroseThreeBandResponse 0 = -1 ∧
      ∃ η₁ η₂ : ℝ, 0 < η₁ ∧ η₁ < 2 ∧ 2 < η₂ ∧ η₂ < 8 ∧
        penroseThreeBandResponse ((η₁ : ℂ) * Complex.I) = (1 / 4 : ℂ) ∧
        penroseThreeBandResponse ((η₂ : ℂ) * Complex.I) = (1 / 4 : ℂ) := by
  let S (η : ℝ) := -2 / (1 + η ^ 2) + waterbagSusceptibility 4 8 4 η
  have hAxis (η : ℝ) : penroseThreeBandResponse ((η : ℂ) * Complex.I) = (S η : ℂ) := by
    have hCenter :
        1 / (-(1 : ℂ) - (η : ℂ) * Complex.I) -
          1 / ((1 : ℂ) - (η : ℂ) * Complex.I) = ((-2 / (1 + η ^ 2) : ℝ) : ℂ) := by
      have hLeft : -(1 : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
        intro h
        have hRe := congrArg Complex.re h
        norm_num [Complex.sub_re, Complex.mul_re] at hRe
      have hRight : (1 : ℂ) - (η : ℂ) * Complex.I ≠ 0 := by
        intro h
        have hRe := congrArg Complex.re h
        norm_num [Complex.sub_re, Complex.mul_re] at hRe
      have hDen : ((1 + η ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at hDen ⊢
      field_simp [hLeft, hRight, hDen]
      linear_combination (2 * (η : ℂ) ^ 2) * Complex.I_sq
    unfold penroseThreeBandResponse
    rw [hCenter, waterbag_response_imaginary 4 8 4 η (by norm_num) (by norm_num)]
    exact (Complex.ofReal_add _ _).symm
  have hCont : Continuous S := by
    unfold S waterbagSusceptibility
    refine Continuous.add ?_ (continuous_const.mul (Continuous.sub ?_ ?_))
    · exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun η ↦ by change (1 : ℝ) + η ^ 2 ≠ 0; positivity)
    · exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun η ↦ by change (4 : ℝ) ^ 2 + η ^ 2 ≠ 0; positivity)
    · exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun η ↦ by change (8 : ℝ) ^ 2 + η ^ 2 ≠ 0; positivity)
  have hZero : S 0 < 1 / 4 := by norm_num [S, waterbagSusceptibility]
  have hMid : 1 / 4 < S 2 := by norm_num [S, waterbagSusceptibility]
  have hEnd : S 8 < 1 / 4 := by norm_num [S, waterbagSusceptibility]
  obtain ⟨η₁, hη₁, hFirst⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    hCont.continuousOn ⟨hZero.le, hMid.le⟩
  obtain ⟨η₂, hη₂, hSecond⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 8)
    hCont.continuousOn ⟨hEnd.le, hMid.le⟩
  refine ⟨?_, η₁, η₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hAtZero := hAxis 0
    norm_num [S, waterbagSusceptibility] at hAtZero
    exact hAtZero
  · exact lt_of_le_of_ne hη₁.1 (fun hEqual ↦ hZero.ne (hEqual ▸ hFirst))
  · exact lt_of_le_of_ne hη₁.2 (fun hEqual ↦ hMid.ne (hEqual ▸ hFirst).symm)
  · exact lt_of_le_of_ne hη₂.1 (fun hEqual ↦ hMid.ne (hEqual ▸ hSecond).symm)
  · exact lt_of_le_of_ne hη₂.2 (fun hEqual ↦ hEnd.ne (hEqual ▸ hSecond))
  · rw [hAxis, hFirst]
    push_cast
    rfl
  · rw [hAxis, hSecond]
    push_cast
    rfl

end Coelestis.Plasma
