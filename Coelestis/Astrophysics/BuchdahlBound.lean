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
Catalogue id: AC-11. Proof author: GPT-6.2 Sol medium.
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
  by_cases hMass : q R ≤ 0
  · have hTerm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R) hMass
    linarith only [hTerm]
  · have hMassPos := lt_of_not_ge hMass
    let slope (r : ℝ) := √(1 - 2 * (r ^ 2 * q r)) * f₁ r / r
    have hqAnti : AntitoneOn q (Ioc 0 R) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hqCont
      · rw [interior_Ioc]
        exact fun r hr => (hq r hr).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro r hr
        rw [(hq r hr).deriv]
        exact hMeanDensity r hr
    have hAnti : AntitoneOn slope (Ioc 0 R) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hSlopeCont
      · rw [interior_Ioc]
        exact fun r hr => (hIsotropy r hr).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro r hr
        rw [(hIsotropy r hr).deriv]
        have hPositive := hLapse r (Ioo_subset_Icc_self hr)
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hMeanDensity r hr)
    let surfacePotential (r : ℝ) := 1 - 2 * (r ^ 2 * q R)
    have hPot : ∀ r ∈ Ioo (0 : ℝ) R,
        0 < 1 - 2 * (r ^ 2 * q r) ∧ 1 - 2 * (r ^ 2 * q r) ≤ surfacePotential r := by
      intro r hr
      have hqLower := hqAnti ⟨hr.1, hr.2.le⟩ ⟨hR, le_rfl⟩ hr.2.le
      have hMassScaled := mul_le_mul_of_nonneg_left hqLower (sq_nonneg r)
      exact ⟨hNoHorizon r ⟨hr.1, hr.2.le⟩, by dsimp [surfacePotential]; linarith only [hMassScaled]⟩
    have hSlope : ∀ r ∈ Ioo (0 : ℝ) R, q R * r / √(surfacePotential r) ≤ f₁ r := by
      intro r hr
      obtain ⟨hLocal, hCompare⟩ := hPot r hr
      have hRoot := Real.sqrt_pos.mpr hLocal
      have hRootLarge := hRoot.trans_le (Real.sqrt_le_sqrt hCompare)
      have hBound : q R ≤ slope r := by
        rw [← hSurfaceSlope]
        exact hAnti ⟨hr.1, hr.2.le⟩ ⟨hR, le_rfl⟩ hr.2.le
      change q R ≤ √(1 - 2 * (r ^ 2 * q r)) * f₁ r / r at hBound
      have hLocalSlope : q R * r / √(1 - 2 * (r ^ 2 * q r)) ≤ f₁ r := by
        rw [div_le_iff₀ hRoot]
        simpa only [mul_comm] using (le_div_iff₀ hr.1).mp hBound
      exact (div_le_div_of_nonneg_left (mul_nonneg hMassPos.le hr.1.le) hRoot
        (Real.sqrt_le_sqrt hCompare)).trans hLocalSlope
    let barrier (r : ℝ) := f r + √(surfacePotential r) / 2
    have hBarrier (r : ℝ) (hr : r ∈ Ioo 0 R) :
        HasDerivAt barrier (f₁ r - q R * r / √(surfacePotential r)) r := by
      have hInner : HasDerivAt surfacePotential (-(4 * q R * r)) r := by
        convert (((hasDerivAt_id r).pow 2).mul_const (2 * q R)).const_sub 1 using 1
        · funext x
          simp only [surfacePotential, Pi.pow_apply, id_eq]
          ring
        · simp only [id_eq]
          ring
      have hNonzero : surfacePotential r ≠ 0 := ((hPot r hr).1.trans_le (hPot r hr).2).ne'
      have hRoot : 0 < √(surfacePotential r) :=
        Real.sqrt_pos.mpr ((hPot r hr).1.trans_le (hPot r hr).2)
      convert (hLapseDeriv r hr).add ((hInner.sqrt hNonzero).div_const 2) using 1
      field_simp [hRoot.ne']
      ring
    have hBarrierMono : MonotoneOn barrier (Icc 0 R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact hLapseCont.add
          ((Real.continuous_sqrt.comp (by unfold surfacePotential; fun_prop)).div_const 2).continuousOn
      · rw [interior_Icc]
        exact fun r hr => (hBarrier r hr).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro r hr
        rw [(hBarrier r hr).deriv]
        exact sub_nonneg.mpr (hSlope r hr)
    have hCompare := hBarrierMono (show 0 ∈ Icc 0 R from ⟨le_rfl, hR.le⟩)
      (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩) hR.le
    have hCentre := hLapse 0 ⟨le_rfl, hR.le⟩
    dsimp [barrier, surfacePotential] at hCompare
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, sub_zero,
      Real.sqrt_one, hSurfaceValue] at hCompare
    have hRoot : 1 / 3 < √(1 - 2 * (R ^ 2 * q R)) := by linarith only [hCentre, hCompare]
    have hSquare := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mpr hRoot
    rw [Real.sq_sqrt (hNoHorizon R ⟨hR, le_rfl⟩).le] at hSquare
    linarith only [hSquare]

end Coelestis.Astrophysics
