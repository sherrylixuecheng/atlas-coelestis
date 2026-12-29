import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic

/-!
# Isotropy about two centres gives homogeneity (AC-09)

The Robertson–Walker statements in the catalogue assume the full Killing algebra. For a scalar
field on a flat spatial slice, homogeneity need not be assumed: a function that depends only on
the distance to `p` and only on the distance to `q ≠ p` is constant, once the space contains a
direction orthogonal to `q - p` (dimension at least two). No continuity is used.
Neither input can be dropped: isotropy about one centre allows any function of the distance, and
in dimension one `cos (π x)` is symmetric about `0` and `1`.

Setting: a real inner product space; isotropy about a point is invariance on its spheres.
Proof sketch: spheres about `p` of radii `ρ` and `ρ'` with `|ρ - ρ'| ≤ 2 ‖q - p‖` contain points at
the same distance from `q`; radii are then joined in finitely many steps.
Not covered: metrics (as opposed to scalars), curved slices, and the spacetime theorem.
Catalogue id: AC-09. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.Astrophysics

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function radial about two distinct points is constant if some unit vector is orthogonal
to the line through them. -/
theorem constant_of_radial_about_two_points {f : E → X} {p q w : E} (hCentres : p ≠ q)
    (hUnit : ‖w‖ = 1) (hOrth : ⟪q - p, w⟫_ℝ = 0)
    (hFirst : ∀ x y, ‖x - p‖ = ‖y - p‖ → f x = f y)
    (hSecond : ∀ x y, ‖x - q‖ = ‖y - q‖ → f x = f y) (x y : E) : f x = f y := by
  let d := ‖q - p‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hCentres.symm)
  let u : E := d⁻¹ • (q - p)
  have hu : ‖u‖ = 1 := by
    change ‖d⁻¹ • (q - p)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
    exact inv_mul_cancel₀ hd.ne'
  have hq : q = p + d • u := by
    rw [show d • u = q - p by simp [u, smul_smul, hd.ne']]
    abel
  have hOrth' : ⟪u, w⟫_ℝ = 0 := by simp [u, real_inner_smul_left, hOrth]
  have hCoord (a b : ℝ) : ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
    simp [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, hu, hUnit, hOrth']
  have hDirection (r : ℝ) : ‖(p + r • u) - p‖ = |r| := by
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hPeriod (r : ℝ) : f (p + r • u) = f (p + (r + 2 * d) • u) := by
    calc
      _ = f (p + (-r) • u) :=
        hFirst _ _ (by rw [hDirection, hDirection, abs_neg])
      _ = _ := by
        apply hSecond
        rw [hq]
        have hDisplacement (a : ℝ) : p + a • u - (p + d • u) = (a - d) • u := by
          rw [sub_smul]
          abel
        simp only [hDisplacement, norm_smul, Real.norm_eq_abs]
        rw [show -r - d = -(r + 2 * d - d) by ring, abs_neg]
  have hNear (r : ℝ) (hr : 0 ≤ r) (hMax : r ≤ 2 * d) : f (p + r • u) = f p := by
    let a := r ^ 2 / (2 * d)
    have hDen : 0 < 2 * d := by positivity
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have har : a ≤ r := by
      apply (div_le_iff₀ hDen).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hMax) hr]
    let b := √(r ^ 2 - a ^ 2)
    have hb : b ^ 2 = r ^ 2 - a ^ 2 := Real.sq_sqrt
      (sub_nonneg.mpr ((sq_le_sq₀ ha hr).mpr har))
    let z := p + (a • u + b • w)
    have hEqual (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : s ^ 2 = t ^ 2) : s = t :=
      le_antisymm ((sq_le_sq₀ hs ht).mp he.le) ((sq_le_sq₀ ht hs).mp he.ge)
    have hRadius : ‖z - p‖ = r := by
      apply hEqual _ _ (norm_nonneg _) hr
      rw [show z - p = a • u + b • w by simp [z], hCoord, hb]
      ring
    have hQRadius : ‖z - q‖ = ‖p - q‖ := by
      apply hEqual _ _ (norm_nonneg _) (norm_nonneg _)
      have hDiff : z - q = (a - d) • u + b • w := by
        rw [hq, sub_smul]
        dsimp [z]
        abel
      have hScalar : a * (2 * d) = r ^ 2 := div_mul_cancel₀ _ hDen.ne'
      rw [hDiff, hCoord, hb, norm_sub_rev]
      change (a - d) ^ 2 + (r ^ 2 - a ^ 2) = d ^ 2
      nlinarith only [hScalar]
    calc
      _ = f z := hFirst _ _ (by rw [hDirection, hRadius, abs_of_nonneg hr])
      _ = _ := hSecond _ _ hQRadius
  have hBounded (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
      (hBound : r ≤ (n + 1 : ℝ) * (2 * d)) : f (p + r • u) = f p := by
    induction n generalizing r with
    | zero =>
        exact hNear r hr (by simpa using hBound)
    | succ n ih =>
        by_cases hSmall : r ≤ 2 * d
        · exact hNear r hr hSmall
        · have hNonneg : 0 ≤ r - 2 * d := sub_nonneg.mpr (le_of_not_ge hSmall)
          have hNext : r - 2 * d ≤ (n + 1 : ℝ) * (2 * d) := by
            rw [Nat.cast_succ] at hBound
            linarith only [hBound]
          rw [← show r - 2 * d + 2 * d = r by ring, ← hPeriod]
          exact ih (r - 2 * d) hNonneg hNext
  have hAt (v : E) : f v = f p := by
    let r := ‖v - p‖
    have hr : 0 ≤ r := norm_nonneg _
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (2 * d))
    have hBound : r ≤ (n + 1 : ℝ) * (2 * d) := by
      have hMin := (div_lt_iff₀ (by positivity : 0 < 2 * d)).mp hn
      linarith only [hMin, hd]
    exact (hFirst v (p + r • u) (by rw [hDirection, abs_of_nonneg hr])).trans
      (hBounded n r hr hBound)
  exact (hAt x).trans (hAt y).symm

/-- On a line the conclusion fails: `cos (π x)` is symmetric about `0` and about `1`. -/
theorem two_centres_insufficient_on_line :
    ∃ f : ℝ → ℝ, (∀ x y, ‖x - 0‖ = ‖y - 0‖ → f x = f y) ∧
      (∀ x y, ‖x - 1‖ = ‖y - 1‖ → f x = f y) ∧ f 0 ≠ f 1 := by
  refine ⟨fun x => Real.cos (Real.pi * x), ?_, ?_, ?_⟩
  · intro x y h
    simp only [sub_zero, Real.norm_eq_abs] at h
    rcases abs_eq_abs.mp h with h | h
    · rw [h]
    · change Real.cos (Real.pi * x) = Real.cos (Real.pi * y)
      rw [h, mul_neg, Real.cos_neg]
  · intro x y h
    simp only [Real.norm_eq_abs] at h
    rcases abs_eq_abs.mp h with h | h
    · rw [show x = y by linarith only [h]]
    · have hArg : Real.pi * x = -(Real.pi * y) + 2 * Real.pi := by
        linear_combination Real.pi * h
      change Real.cos (Real.pi * x) = Real.cos (Real.pi * y)
      rw [hArg, Real.cos_add_two_pi, Real.cos_neg]
  · norm_num

end Coelestis.Astrophysics
