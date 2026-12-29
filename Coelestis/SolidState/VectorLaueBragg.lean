import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic

/-!
# SS-01 · From the vector Laue condition to Bragg reflection

In a real inner-product space let `G = k' - k`. Equal lengths of `k` and `k + G` are equivalent to
`2 ⟪k, G⟫ = -‖G‖²`; then `k + G` is the mirror image of `k` in the plane normal to `G`. If
`G = n G₀`, `‖k‖ = 2 π / λ` and the plane spacing is `d = 2 π / ‖G₀‖`, the glancing-angle sine
`‖G‖ / (2 ‖k‖)` satisfies `2 d sin θ = n λ`.

The scalar equation does not imply the vector condition: a transfer of the right length and the
wrong direction satisfies it but is not an integer multiple of `2 π` along a lattice vector.
Membership of `G` in the reciprocal lattice versus unit phases is already in physlib
(`dualCharacter_eq_one_iff`) and is not repeated.

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Elastic scattering by `G`, in inner-product form. -/
theorem elastic_iff_inner (k G : E) : ‖k + G‖ = ‖k‖ ↔ 2 * ⟪k, G⟫ = -‖G‖ ^ 2 := by
  have h := norm_add_sq_real k G
  constructor
  · intro hNorm
    rw [hNorm] at h
    linarith
  · intro hInner
    have hSq : ‖k + G‖ ^ 2 = ‖k‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- An elastically scattered wave vector is the mirror image in the plane normal to `G`. -/
theorem elastic_eq_reflection {k G : E} (hG : G ≠ 0) (hElastic : ‖k + G‖ = ‖k‖) :
    k + G = k - (2 * ⟪k, G⟫ / ‖G‖ ^ 2) • G := by
  have hInner := (elastic_iff_inner k G).mp hElastic
  rw [hInner, neg_div, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hG)),
    neg_smul, one_smul, sub_neg_eq_add]

/-- The sine of the angle between `k` and the reflecting plane. -/
theorem elastic_glancing_sine {k G : E} (hk : k ≠ 0) (hG : G ≠ 0) (hElastic : ‖k + G‖ = ‖k‖) :
    |⟪k, G⟫| / (‖k‖ * ‖G‖) = ‖G‖ / (2 * ‖k‖) := by
  have hInner := (elastic_iff_inner k G).mp hElastic
  have hSign : ⟪k, G⟫ ≤ 0 := by nlinarith [sq_nonneg ‖G‖]
  rw [abs_of_nonpos hSign, show -⟪k, G⟫ = ‖G‖ ^ 2 / 2 by linarith]
  field_simp [norm_ne_zero_iff.mpr hk, norm_ne_zero_iff.mpr hG] <;> ring

/-- **Bragg's law** from the vector condition `G = n G₀`, with `d = 2 π / ‖G₀‖`. -/
theorem bragg_of_vector_laue {k G₀ : E} {n : ℕ} {lam : ℝ} (hn : n ≠ 0) (hLam : 0 < lam)
    (hG₀ : G₀ ≠ 0) (hWave : ‖k‖ = 2 * Real.pi / lam) (hElastic : ‖k + (n : ℝ) • G₀‖ = ‖k‖) :
    2 * (2 * Real.pi / ‖G₀‖) * (|⟪k, (n : ℝ) • G₀⟫| / (‖k‖ * ‖(n : ℝ) • G₀‖)) = n * lam := by
  have hNormK : 0 < ‖k‖ := by rw [hWave]; positivity
  have hk : k ≠ 0 := norm_pos_iff.mp hNormK
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hG : (n : ℝ) • G₀ ≠ 0 := smul_ne_zero hnR.ne' hG₀
  rw [elastic_glancing_sine hk hG hElastic, norm_smul, Real.norm_eq_abs,
    abs_of_pos hnR, hWave]
  field_simp [Real.pi_ne_zero, hLam.ne', norm_ne_zero_iff.mpr hG₀] <;> ring

/-- A planar transfer with the length but not the direction of `2 π e₁`: the scalar Bragg equation
holds with `d = 1`, `n = 1`, yet the phase along `e₁` is `3/5` of a turn. -/
theorem scalar_bragg_insufficient :
    ((3 / 5 : ℝ) * (2 * Real.pi)) ^ 2 + ((4 / 5 : ℝ) * (2 * Real.pi)) ^ 2 = (2 * Real.pi) ^ 2 ∧
      ¬ ∃ m : ℤ, (3 / 5 : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) := by
  refine ⟨by ring, ?_⟩
  rintro ⟨m, hm⟩
  have heq : (3 / 5 : ℝ) = (m : ℝ) :=
    mul_right_cancel₀ (mul_ne_zero (by norm_num) Real.pi_ne_zero) hm
  have hlo : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by linarith)
  have hhi : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
  omega

end Coelestis.SolidState
