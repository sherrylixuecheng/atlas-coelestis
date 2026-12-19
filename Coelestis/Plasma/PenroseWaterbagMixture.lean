import Coelestis.Plasma.PenroseWaterbag
import Mathlib.Basic.Complex.BigOperators

/-!
# Penrose unstable root for finite positive symmetric waterbag mixtures (PL-13)

Superpose finitely many symmetric two-band velocity distributions with
nonnegative heights. The zero-speed susceptibility is the sum of their
Penrose threshold contributions. At an imaginary phase speed above all
outer band edges every contribution is nonpositive. The summed response
is continuous, so a wavenumber below the summed threshold has a strictly
positive imaginary root. This gives a sufficient condition for growing
modes, leaving general equilibria and a necessity statement open.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Plasma

/-- A positive symmetric waterbag mixture has an imaginary root below its threshold. -/
theorem penrose_waterbag_mixture_growing_mode {ι : Type*} [Fintype ι]
    (a b h : ι → ℝ) (B k : ℝ) (hB : 0 < B) (hk : 0 < k)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) (hh : ∀ i, 0 ≤ h i)
    (hbound : ∀ i, b i ≤ B)
    (hThreshold : k ^ 2 < ∑ i, 2 * h i * (1 / a i - 1 / b i)) :
    ∃ η : ℝ, 0 < η ∧ η < B ∧
      (∑ i, waterbagDielectricResponse (a i) (b i) (h i) ((η : ℂ) * Complex.I)) =
        (k : ℂ) ^ 2 := by
  let S (η : ℝ) := ∑ i, waterbagSusceptibility (a i) (b i) (h i) η
  have hb (i : ι) : 0 < b i := (ha i).trans (hab i)
  have hZero : S 0 = ∑ i, 2 * h i * (1 / a i - 1 / b i) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold waterbagSusceptibility
    field_simp [(ha i).ne', (hb i).ne'] <;> ring
  have hEnd : S B ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hDenA : 0 < a i ^ 2 + B ^ 2 := by positivity
    have hDenB : 0 < b i ^ 2 + B ^ 2 := by positivity
    have hProd : a i * b i ≤ B ^ 2 := by
      have := mul_le_mul ((hab i).le.trans (hbound i)) (hbound i) (hb i).le hB.le
      linarith
    unfold waterbagSusceptibility
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hh i))
    apply sub_nonpos.mpr
    apply (div_le_div_iff₀ hDenA hDenB).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (hab i).le) (sub_nonneg.mpr hProd)]
  have hContinuous : Continuous S := by
    apply continuous_finsetSum
    intro i _
    unfold waterbagSusceptibility
    have hDA (v : ℝ) (hv : 0 < v) : Continuous (fun η : ℝ => v / (v ^ 2 + η ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun η => (add_pos_of_pos_of_nonneg (sq_pos_of_pos hv) (sq_nonneg η)).ne')
    exact continuous_const.mul ((hDA (a i) (ha i)).sub (hDA (b i) (hb i)))
  have hLow : S B < k ^ 2 := hEnd.trans_lt (by positivity)
  have hHigh : k ^ 2 < S 0 := by rwa [hZero]
  obtain ⟨η, hη, hEq⟩ := intermediate_value_Icc' hB.le hContinuous.continuousOn
    ⟨hLow.le, hHigh.le⟩
  refine ⟨η, lt_of_le_of_ne hη.1 (fun he => hHigh.ne (by simpa [← he] using hEq.symm)),
    lt_of_le_of_ne hη.2 (fun he => hLow.ne (by simpa [he] using hEq)), ?_⟩
  simp_rw [fun i => waterbag_response_imaginary (a i) (b i) (h i) η (ha i) (hb i)]
  change (∑ i, ((waterbagSusceptibility (a i) (b i) (h i) η : ℝ) : ℂ)) =
    (k : ℂ) ^ 2
  rw [← Complex.ofReal_sum]
  change (S η : ℂ) = (k : ℂ) ^ 2
  rw [hEq, Complex.ofReal_pow]

end Coelestis.Plasma
