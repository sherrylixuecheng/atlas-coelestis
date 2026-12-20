import Mathlib

/-!
# CD-20 · Positive gradient integral for a bounded decreasing critical profile

For a differentiable whole-line order parameter with values in (0,1)
and a continuous derivative in [-2,0), the integrated squared gradient
on expanding intervals is increasing, bounded, and strictly positive
on the first nontrivial interval. This yields a finite positive gradient
term for a critical planar interface once the profile bounds have been
established. The theorem does not construct that profile.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.CondensedMatter

/-- A bounded monotone profile with bounded slope gives a finite nonzero
whole-line squared-gradient limit. -/
theorem gl_critical_gradient_limit (f df : ℝ → ℝ) (hf : ∀ x, 0 < f x ∧ f x < 1)
    (hd : ∀ x, HasDerivAt f (df x) x) (hc : Continuous df)
    (hn : ∀ x, df x < 0) (hb : ∀ x, -2 ≤ df x) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ), df x ^ 2) atTop (𝓝 L) := by
  let A (n : ℕ) : ℝ := ∫ x in -(n:ℝ)..(n:ℝ), df x ^ 2
  have hsq : Continuous (fun x => df x ^ 2) := hc.pow 2
  have hlin : Continuous (fun x => (-2 : ℝ) * df x) := continuous_const.mul hc
  have hEnds (n : ℕ) : -(n:ℝ) ≤ (n:ℝ) :=
    (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
  have hmono : Monotone A := by
    intro n m hnm
    have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    change (∫ x in -(n:ℝ)..(n:ℝ), df x ^ 2) ≤ ∫ x in -(m:ℝ)..(m:ℝ), df x ^ 2
    exact intervalIntegral.integral_mono_interval (neg_le_neg hcast) (hEnds n) hcast
      (Eventually.of_forall fun x => sq_nonneg (df x)) (hsq.intervalIntegrable _ _)
  have hbound (n : ℕ) : A n ≤ 2 := by
    have hle : A n ≤ ∫ x in -(n:ℝ)..(n:ℝ), (-2 : ℝ) * df x := by
      apply intervalIntegral.integral_mono_on (hEnds n)
        (hsq.intervalIntegrable _ _) (hlin.intervalIntegrable _ _)
      intro x _
      nlinarith [mul_nonneg (neg_nonneg.mpr (hn x).le) (show 0 ≤ df x + 2 by linarith [hb x])]
    have hFTC : (∫ x in -(n:ℝ)..(n:ℝ), df x) = f (n:ℝ) - f (-(n:ℝ)) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul, hFTC] at hle
    linarith [(hf (n:ℝ)).1, (hf (-(n:ℝ))).2]
  have hBdd : BddAbove (Set.range A) := ⟨2, by
    rintro _ ⟨n, rfl⟩
    exact hbound n⟩
  have hpositive : 0 < A 1 := by
    change 0 < ∫ x in -((1 : ℕ) : ℝ)..((1 : ℕ) : ℝ), df x ^ 2
    apply intervalIntegral.integral_pos (by norm_num) hsq.continuousOn
    · intro x _
      exact sq_nonneg (df x)
    · exact ⟨0, by norm_num, sq_pos_of_ne_zero (hn 0).ne⟩
  exact ⟨⨆ n, A n, hpositive.trans_le (le_ciSup hBdd 1), tendsto_atTop_ciSup hmono hBdd⟩

end Coelestis.CondensedMatter
