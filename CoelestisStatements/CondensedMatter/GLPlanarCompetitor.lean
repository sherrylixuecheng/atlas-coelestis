import CoelestisStatements.CondensedMatter.GLPlanarInterfaceIntegral

/-!
# CD-20 · Sign of the whole-line energy of a planar competitor

The Bogomolny endpoint correction tends to zero along symmetric
intervals. With nonnegative gradient coefficient every limiting
energy is nonnegative. If that coefficient is positive and the two
amplitude limits differ, a fixed finite interval has positive
gradient energy. This gives a strict lower bound for the energy
of each such competitor. The result does not assert a strictly
positive infimum over all competitors.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.CondensedMatter

private theorem gl_planar_competitor_lower (κ E g : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundaryLeft : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0))
    (hBoundaryRight : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E))
    (hκ : 0 ≤ (κ ^ 2)⁻¹ - 2)
    (hg : ∀ᶠ n : ℕ in atTop, g ≤ ∫ x in -(n : ℝ)..(n : ℝ), df x ^ 2) :
    ((κ ^ 2)⁻¹ - 2) * g ≤ E := by
  let B (n : ℕ) := Real.sqrt 2 *
    (A (n : ℝ) * f (n : ℝ) ^ 2 - A (-(n : ℝ)) * f (-(n : ℝ)) ^ 2)
  let W (n : ℕ) := ∫ x in -(n : ℝ)..(n : ℝ), glPlanarDensity κ (f x) (df x) (A x) (dA x)
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB : Tendsto B atTop (𝓝 0) := by
    have h := ((hBoundaryRight.comp hN).sub
      (hBoundaryLeft.comp (tendsto_neg_atTop_atBot.comp hN))).const_mul (Real.sqrt 2)
    simpa only [B, Function.comp_apply, sub_self, mul_zero] using h
  have hlim : Tendsto (fun n => W n + B n) atTop (𝓝 E) := by
    simpa only [add_zero] using hEnergy.add hB
  apply ge_of_tendsto hlim
  filter_upwards [hg] with n hn
  have h := glPlanar_integrated_bogomolny κ (-(n : ℝ)) (n : ℝ) f df A dA hF hA hdf hdA
  change W n + B n = _ at h
  rw [h]
  have hi : 0 ≤ ∫ x in -(n : ℝ)..(n : ℝ),
      ((dA x - (1 - f x ^ 2) / Real.sqrt 2) ^ 2 + (Real.sqrt 2 * df x + A x * f x) ^ 2) :=
    intervalIntegral.integral_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (fun x _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hn hκ).trans (le_add_of_nonneg_left hi)

theorem gl_planar_competitor_nonneg (κ E : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hBoundaryLeft : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0))
    (hBoundaryRight : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E))
    (hκ : 0 ≤ (κ ^ 2)⁻¹ - 2) :
    0 ≤ E := by
  have hg : ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ x in -(n : ℝ)..(n : ℝ), df x ^ 2 :=
    Eventually.of_forall fun n =>
      intervalIntegral.integral_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (fun x _ => sq_nonneg (df x))
  simpa only [mul_zero] using gl_planar_competitor_lower κ E 0 f df A dA
    hF hA hdf hdA hBoundaryLeft hBoundaryRight hEnergy hκ hg

theorem gl_planar_competitor_pos (κ E : ℝ) (f df A dA : ℝ → ℝ)
    (hF : ∀ x, HasDerivAt f (df x) x) (hA : ∀ x, HasDerivAt A (dA x) x)
    (hdf : Continuous df) (hdA : Continuous dA)
    (hLeft : Tendsto f atBot (𝓝 1)) (hRight : Tendsto f atTop (𝓝 0))
    (hBoundaryLeft : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0))
    (hBoundaryRight : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0))
    (hEnergy : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E))
    (hκ : 0 < (κ ^ 2)⁻¹ - 2) :
    0 < E := by
  obtain ⟨x, hx⟩ : ∃ x, df x ≠ 0 := by
    by_contra! hz
    have hf (x : ℝ) : f x = f 0 :=
      is_const_of_deriv_eq_zero (fun y => (hF y).differentiableAt)
        (fun y => (hF y).deriv.trans (hz y)) x 0
    have hL : Tendsto f atBot (𝓝 (f 0)) :=
      tendsto_const_nhds.congr (fun x => (hf x).symm)
    have hR : Tendsto f atTop (𝓝 (f 0)) :=
      tendsto_const_nhds.congr (fun x => (hf x).symm)
    exact one_ne_zero ((tendsto_nhds_unique hLeft hL).trans (tendsto_nhds_unique hR hRight))
  obtain ⟨m, hm⟩ := exists_nat_gt |x|
  have hm₀ : 0 < (m : ℝ) := (abs_nonneg x).trans_lt hm
  let g := ∫ y in -(m : ℝ)..(m : ℝ), df y ^ 2
  have hg : 0 < g :=
    intervalIntegral.integral_pos (by linarith) (hdf.pow 2).continuousOn
      (fun y _ => sq_nonneg (df y)) ⟨x, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
        sq_pos_of_ne_zero hx⟩
  have htail : ∀ᶠ n : ℕ in atTop, g ≤ ∫ x in -(n : ℝ)..(n : ℝ), df x ^ 2 := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have hn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact intervalIntegral.integral_mono_interval (neg_le_neg hn') (by linarith) hn'
      (Eventually.of_forall fun x => sq_nonneg (df x))
      ((hdf.pow 2).intervalIntegrable _ _)
  exact (mul_pos hκ hg).trans_le (gl_planar_competitor_lower κ E g f df A dA
    hF hA hdf hdA hBoundaryLeft hBoundaryRight hEnergy hκ.le htail)

end Coelestis.CondensedMatter
