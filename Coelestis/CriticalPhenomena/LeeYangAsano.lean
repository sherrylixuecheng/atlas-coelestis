import Mathlib

/-!
# CP-08 · Open unit disk stability under Asano contraction

Bivariate multiaffine nonvanishing implies a norm inequality on each
one-variable slice. Extend the two families of inequalities to the closed
disk and evaluate at ±1. Adding the four squared inequalities bounds the
bilinear coefficient by the constant coefficient. This permits a single
vertex-variable contraction. Iterating on an arbitrary finite Ising graph
also requires a compatible edge-product encoding.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

private theorem leeYang_slice_norm (u v : ℂ)
    (h : ∀ z : ℂ, ‖z‖ < 1 → u + v * z ≠ 0) : ‖v‖ ≤ ‖u‖ := by
  by_contra! hn
  have hv : v ≠ 0 := by
    intro hv
    simpa [hv, not_lt.mpr (norm_nonneg u)] using hn
  have hroot : ‖-u / v‖ < 1 := by
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hv)]
    exact hn
  apply h _ hroot
  field_simp [hv]
  <;> ring

/-- If a bivariate multiaffine polynomial is nonzero on the bidisc,
its Asano contraction is nonzero on the disc. -/
theorem leeYang_asano_contract (A B C D : ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
      A + B * z + (C + D * z) * w ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) : A + D * z ≠ 0 := by
  have hslice (q : ℂ) (hq : ‖q‖ < 1) : ‖C + D * q‖ ≤ ‖A + B * q‖ :=
    leeYang_slice_norm _ _ fun w hw => h q w hq hw
  have hswap (q : ℂ) (hq : ‖q‖ < 1) : ‖B + D * q‖ ≤ ‖A + C * q‖ := by
    apply leeYang_slice_norm
    intro w hw
    have he : A + C * q + (B + D * q) * w = A + B * w + (C + D * w) * q := by ring
    rw [he]
    exact h w q hw hq
  have hclosed (u v r s : ℂ)
      (hh : ∀ q : ℂ, ‖q‖ < 1 → ‖u + v * q‖ ≤ ‖r + s * q‖)
      (q : ℂ) (hq : ‖q‖ ≤ 1) : ‖u + v * q‖ ≤ ‖r + s * q‖ := by
    apply le_on_closure (s := Metric.ball (0 : ℂ) 1) (fun x hx => hh x (by simpa using hx))
      (by fun_prop) (by fun_prop)
    rw [closure_ball _ one_ne_zero]
    simpa using hq
  have hp₁ : ‖C + D‖ ≤ ‖A + B‖ := by
    simpa using hclosed C D A B hslice 1 (by norm_num)
  have hm₁ : ‖C - D‖ ≤ ‖A - B‖ := by
    simpa [sub_eq_add_neg] using hclosed C D A B hslice (-1) (by norm_num)
  have hp₂ : ‖B + D‖ ≤ ‖A + C‖ := by
    simpa using hclosed B D A C hswap 1 (by norm_num)
  have hm₂ : ‖B - D‖ ≤ ‖A - C‖ := by
    simpa [sub_eq_add_neg] using hclosed B D A C hswap (-1) (by norm_num)
  have hsq (u v : ℂ) (huv : ‖u‖ ≤ ‖v‖) : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    gcongr
  have h₁ := hsq _ _ hp₁
  have h₂ := hsq _ _ hm₁
  have h₃ := hsq _ _ hp₂
  have h₄ := hsq _ _ hm₂
  have hDA : ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im] at h₁ h₂ h₃ h₄ ⊢
    nlinarith only [h₁, h₂, h₃, h₄]
  have hA : A ≠ 0 := by simpa using h 0 0 (by norm_num) (by norm_num)
  have hDA' : ‖D‖ ≤ ‖A‖ := by
    by_contra! hh
    exact (not_lt_of_ge hDA) (pow_lt_pow_left₀ hh (norm_nonneg A) (by decide : 2 ≠ 0))
  intro hzroot
  have he : A = -(D * z) := by linear_combination hzroot
  have hsmall : ‖D‖ * ‖z‖ < ‖A‖ :=
    (mul_le_mul_of_nonneg_right hDA' (norm_nonneg z)).trans_lt
      (by simpa using mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hA))
  have hnorm := congrArg (fun u : ℂ => ‖u‖) he
  rw [norm_neg, norm_mul] at hnorm
  exact hsmall.ne hnorm.symm

end Coelestis.CriticalPhenomena
