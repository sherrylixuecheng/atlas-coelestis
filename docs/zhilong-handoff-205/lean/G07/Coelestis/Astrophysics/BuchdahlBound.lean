import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Buchdahl's bound for nonincreasing mean density (AC-11)

AC-11 covers the constant-density interior. For a static perfect-fluid sphere with metric
`-f² dt² + dr²/(1 - 2m(r)/r) + r² dΩ²` in units `G = c = 1`, put `q(r) = m(r)/r³`, which is
`4π/3` times the mean density inside `r`. Isotropy of the pressure is the equation
`(√(1 - 2r²q) f'/r)' = f q' / √(1 - 2r²q)`. If `q' ≤ 0`, the lapse is positive up to the centre and
`f` joins the Schwarzschild exterior in value and first derivative at `R`, then `2M/R < 8/9`.
A nonincreasing density implies `q' ≤ 0`; positivity of the pressure is not used.

Setting: the isotropy equation, regularity and the matching at `R` are hypotheses. A density jump
at `R` is allowed, since only `q` and `√(1 - 2r²q) f'/r` need one-sided continuity there.
Proof sketch: `√(1 - 2r²q) f'/r ≥ M/R³`, so `f + ½√(1 - 2Mr²/R³)` is nondecreasing;
compare the centre with the surface.
Catalogue id: AC-11. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Astrophysics

/-- Buchdahl's bound. `q r = m(r)/r³`, so `2 * (R ^ 2 * q R)` is the surface compactness. -/
theorem buchdahl_bound {R : ℝ} (hR : 0 < R) {f f₁ q q₁ : ℝ → ℝ}
    (hNoHorizon : ∀ r ∈ Ioc 0 R, 0 < 1 - 2 * (r ^ 2 * q r))
    (hq : ∀ r ∈ Ioo 0 R, HasDerivAt q (q₁ r) r)
    (hMeanDensity : ∀ r ∈ Ioo 0 R, q₁ r ≤ 0)
    (hqCont : ContinuousOn q (Ioc 0 R))
    (hLapse : ∀ r ∈ Icc 0 R, 0 < f r)
    (hLapseCont : ContinuousOn f (Icc 0 R))
    (hLapseDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt f (f₁ r) r)
    (hIsotropy : ∀ r ∈ Ioo 0 R,
      HasDerivAt (fun x => √(1 - 2 * (x ^ 2 * q x)) * f₁ x / x)
        (f r / √(1 - 2 * (r ^ 2 * q r)) * q₁ r) r)
    (hSlopeCont : ContinuousOn (fun x => √(1 - 2 * (x ^ 2 * q x)) * f₁ x / x) (Ioc 0 R))
    (hSurfaceValue : f R = √(1 - 2 * (R ^ 2 * q R)))
    (hSurfaceSlope : √(1 - 2 * (R ^ 2 * q R)) * f₁ R / R = q R) :
    2 * (R ^ 2 * q R) < 8 / 9 := by
  rcases lt_or_ge (q R) 0 with hNegative | hMass
  · have : R ^ 2 * q R < 0 := mul_neg_of_pos_of_neg (pow_pos hR 2) hNegative
    linarith
  have hSurface : R ∈ Ioc 0 R := ⟨hR, le_rfl⟩
  have hqAnti : AntitoneOn q (Ioc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := q₁) (convex_Ioc 0 R) hqCont
    · rw [interior_Ioc]
      exact fun r hr => (hq r hr).hasDerivWithinAt
    · rw [interior_Ioc]
      exact hMeanDensity
  have hSlopeAnti :
      AntitoneOn (fun x => √(1 - 2 * (x ^ 2 * q x)) * f₁ x / x) (Ioc 0 R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun r => f r / √(1 - 2 * (r ^ 2 * q r)) * q₁ r) (convex_Ioc 0 R) hSlopeCont
    · rw [interior_Ioc]
      exact fun r hr => (hIsotropy r hr).hasDerivWithinAt
    · rw [interior_Ioc]
      exact fun r hr => mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hLapse r ⟨hr.1.le, hr.2.le⟩).le (Real.sqrt_nonneg _)) (hMeanDensity r hr)
  have hInside (r : ℝ) (hr : r ∈ Icc 0 R) : 0 < 1 - 2 * (r ^ 2 * q R) := by
    have hSquare : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
    have := mul_le_mul_of_nonneg_right hSquare hMass
    linarith [hNoHorizon R hSurface]
  have hComparison (r : ℝ) (hr : r ∈ Icc 0 R) :
      HasDerivAt (fun x => √(1 - 2 * (x ^ 2 * q R)) / 2)
        (-(r * q R / √(1 - 2 * (r ^ 2 * q R)))) r := by
    have hSquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r :=
      ((hasDerivAt_id' r).fun_pow 2).congr_deriv (by norm_num)
    have hInner : HasDerivAt (fun x => 1 - 2 * (x ^ 2 * q R)) (-(2 * (2 * r * q R))) r :=
      ((hSquare.mul_const (q R)).const_mul 2).const_sub 1
    have hRoot : √(1 - 2 * (r ^ 2 * q R)) ≠ 0 := (Real.sqrt_pos.mpr (hInside r hr)).ne'
    refine ((hInner.sqrt (hInside r hr).ne').div_const 2).congr_deriv ?_
    field_simp
    ring
  have hMono : MonotoneOn (fun x => f x + √(1 - 2 * (x ^ 2 * q R)) / 2) (Icc 0 R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun r => f₁ r + -(r * q R / √(1 - 2 * (r ^ 2 * q R)))) (convex_Icc 0 R)
    · exact hLapseCont.add fun r hr => (hComparison r hr).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun r hr =>
        ((hLapseDeriv r hr).fun_add (hComparison r ⟨hr.1.le, hr.2.le⟩)).hasDerivWithinAt
    · rw [interior_Icc]
      intro r hr
      have hrMem : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
      have hSlope := hSlopeAnti hrMem hSurface hr.2.le
      simp only [hSurfaceSlope] at hSlope
      have hRoot : 0 < √(1 - 2 * (r ^ 2 * q r)) := Real.sqrt_pos.mpr (hNoHorizon r hrMem)
      have hRootLe : √(1 - 2 * (r ^ 2 * q r)) ≤ √(1 - 2 * (r ^ 2 * q R)) := by
        apply Real.sqrt_le_sqrt
        have := mul_le_mul_of_nonneg_left (hqAnti hrMem hSurface hr.2.le) (sq_nonneg r)
        linarith
      have hNumerator : 0 ≤ r * q R := mul_nonneg hr.1.le hMass
      have hFirst : r * q R / √(1 - 2 * (r ^ 2 * q r)) ≤ f₁ r := by
        rw [div_le_iff₀ hRoot]
        rw [le_div_iff₀ hr.1] at hSlope
        linarith
      have hSecond : r * q R / √(1 - 2 * (r ^ 2 * q R)) ≤ r * q R / √(1 - 2 * (r ^ 2 * q r)) :=
        div_le_div_of_nonneg_left hNumerator hRoot hRootLe
      linarith
  have hEnds := hMono ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR.le
  have hCentre := hLapse 0 ⟨le_rfl, hR.le⟩
  norm_num at hEnds
  rw [hSurfaceValue] at hEnds
  have hRootLarge : 1 / 3 < √(1 - 2 * (R ^ 2 * q R)) := by linarith
  have hSquare := Real.sq_sqrt (hNoHorizon R hSurface).le
  nlinarith

end Coelestis.Astrophysics
