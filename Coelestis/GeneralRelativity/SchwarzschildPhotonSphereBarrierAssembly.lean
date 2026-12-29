import Coelestis.GeneralRelativity.KillingOrbits
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# GR-49 · Null geodesics and the Schwarzschild photon-sphere barrier

In units `G = c = 1`, an equatorial exterior null geodesic has conserved Killing energy
and angular momentum. The peak of the null radial potential is at `r = 3M`. The exact
potential deficit factors as a square in `r - 3M` times a positive coefficient.

Below the peak an exterior ray starting outside the sphere remains outside. Above the peak
the radial derivative never vanishes. At the critical energy, an exponential comparison for
the squared radial distance from the sphere prevents arrival in finite affine parameter.
The comparisons apply on a supplied compact affine segment.

Catalogue id: GR-49. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set

namespace Coelestis.GeneralRelativity

/-- The global null effective-potential deficit from its photon-sphere value. -/
theorem schwarzschild_null_potential_peak_deficit (M L r : ℝ) (hM : 0 < M) (hr : 0 < r) :
    L ^ 2 / (27 * M ^ 2) - schwarzschildVeff M 0 L r =
      L ^ 2 * (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) := by
  unfold schwarzschildVeff
  field_simp [hM.ne', hr.ne'] <;> ring

/-- Energy thresholds and the finite-affine-time critical barrier for actual exterior
equatorial null geodesics with positive angular momentum. -/
theorem schwarzschild_null_photon_sphere_affine_barrier {M τ₀ τ₁ : ℝ}
    (hM : 0 < M) (hInterval : τ₀ < τ₁) (q v a : ℝ → Fin 4 → ℝ)
    (hExterior : ∀ τ ∈ Icc τ₀ τ₁, q τ ∈ Lightlike.schU M)
    (hVelocity : ∀ τ ∈ Icc τ₀ τ₁, HasDerivAt q (v τ) τ)
    (hAccel : ∀ τ ∈ Icc τ₀ τ₁, ∀ j, HasDerivAt (fun s => v s j) (a τ j) τ)
    (hGeodesic : ∀ τ ∈ Icc τ₀ τ₁,
      IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ))
    (hEquator : ∀ τ ∈ Icc τ₀ τ₁, q τ 2 = π / 2)
    (hNull : ∀ τ ∈ Icc τ₀ τ₁, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = 0)
    (hL : 0 < schwarzschildAngularMomentum (q τ₀) (v τ₀)) :
    let E := schwarzschildEnergy M (q τ₀) (v τ₀)
    let L := schwarzschildAngularMomentum (q τ₀) (v τ₀)
    let peak := L ^ 2 / (27 * M ^ 2)
    let C := 1 + L ^ 2 / (27 * M ^ 4)
    (E ^ 2 < peak → 3 * M < q τ₀ 1 → ∀ τ ∈ Icc τ₀ τ₁, 3 * M < q τ 1) ∧
    (peak < E ^ 2 → ∀ τ ∈ Icc τ₀ τ₁, v τ 1 ≠ 0) ∧
    (E ^ 2 = peak →
      (∀ τ ∈ Icc τ₀ τ₁, (q τ₀ 1 - 3 * M) ^ 2 ≤
        Real.exp (2 * C * (τ - τ₀)) * (q τ 1 - 3 * M) ^ 2) ∧
      (3 * M < q τ₀ 1 → ∀ τ ∈ Icc τ₀ τ₁, 3 * M < q τ 1)) := by
  intro E L peak C
  have hRadiusD (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
      HasDerivAt (fun t => q t 1) (v τ 1) τ :=
    hasDerivAt_pi.mp (hVelocity τ hτ) 1
  have hRadiusCont : ContinuousOn (fun t => q t 1) (Icc τ₀ τ₁) :=
    fun τ hτ => (hRadiusD τ hτ).continuousAt.continuousWithinAt
  have hPole (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) : v τ 2 = 0 := by
    have hD : HasDerivAt (fun t => q t 2) (v τ 2) τ :=
      hasDerivAt_pi.mp (hVelocity τ hτ) 2
    have hConst : HasDerivWithinAt (fun t => q t 2) 0 (Icc τ₀ τ₁) τ :=
      (hasDerivAt_const τ (π / 2)).hasDerivWithinAt.congr_of_mem hEquator hτ
    have hUnique := uniqueDiffOn_Icc hInterval τ hτ
    exact (hD.hasDerivWithinAt.derivWithin hUnique).symm.trans (hConst.derivWithin hUnique)
  have hR (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) : 2 * M < q τ 1 := (hExterior τ hτ).1
  have hRpos (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) : 0 < q τ 1 := by
    linarith [hR τ hτ]
  have hRadial (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
      (v τ 1) ^ 2 + schwarzschildVeff M 0 L (q τ 1) = E ^ 2 := by
    have hLapse : 1 - 2 * M / q τ 1 ≠ 0 :=
      (sub_pos.mpr ((div_lt_one (hRpos τ hτ)).mpr (hR τ hτ))).ne'
    obtain ⟨hEτ, hLτ⟩ :=
      schwarzschild_energy_angularMomentum_conserved hM q v a hExterior hVelocity hAccel
        hGeodesic τ hτ
    have h := schwarzschild_radial_equation M 0 (q τ) (v τ) (hRpos τ hτ).ne'
      hLapse (hEquator τ hτ) (hPole τ hτ) (by simpa only [neg_zero] using hNull τ hτ)
    rwa [hEτ, hLτ] at h
  have hDeficit (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
      peak - schwarzschildVeff M 0 L (q τ 1) =
        L ^ 2 * (q τ 1 - 3 * M) ^ 2 * (q τ 1 + 6 * M) /
          (27 * M ^ 2 * (q τ 1) ^ 3) :=
    schwarzschild_null_potential_peak_deficit M L _ hM (hRpos τ hτ)
  have hNoCross (hNever : ∀ τ ∈ Icc τ₀ τ₁, q τ 1 ≠ 3 * M)
      (hStart : 3 * M < q τ₀ 1) : ∀ τ ∈ Icc τ₀ τ₁, 3 * M < q τ 1 := by
    intro τ hτ
    by_contra! hBelow
    have hSub : Icc τ₀ τ ⊆ Icc τ₀ τ₁ :=
      fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
    obtain ⟨s, hs, hEq⟩ := intermediate_value_Icc' hτ.1 (hRadiusCont.mono hSub)
      (show 3 * M ∈ Icc (q τ 1) (q τ₀ 1) from ⟨hBelow, hStart.le⟩)
    exact hNever s (hSub hs) hEq
  refine ⟨?_, ?_, ?_⟩
  · intro hLow
    apply hNoCross
    intro τ hτ hEq
    have hGap := hDeficit τ hτ
    rw [hEq, sub_self] at hGap
    simp at hGap
    have hEnergy := hRadial τ hτ
    rw [hEq] at hEnergy
    linarith [sq_nonneg (v τ 1)]
  · intro hHigh τ hτ hStop
    have hGap := hDeficit τ hτ
    have hNonneg : 0 ≤ peak - schwarzschildVeff M 0 L (q τ 1) := by
      rw [hGap]
      have hPositive := hRpos τ hτ
      positivity
    have hEnergy := hRadial τ hτ
    rw [hStop] at hEnergy
    simp at hEnergy
    linarith
  · intro hCritical
    let B := L ^ 2 / (27 * M ^ 4)
    have hC : C = 1 + B := rfl
    have hB : 0 ≤ B := by
      dsimp [B]
      have hLp : 0 < L := hL
      positivity
    have hSpeed (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
        (v τ 1) ^ 2 ≤ B * (q τ 1 - 3 * M) ^ 2 := by
      let r := q τ 1
      have hr : 0 < r := hRpos τ hτ
      have hOuter : 2 * M < r := hR τ hτ
      have hScale : M ^ 2 * (r + 6 * M) ≤ r ^ 3 := by
        have hSquares : 0 ≤ r ^ 2 - 4 * M ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hOuter.le) (show 0 ≤ r + 2 * M by positivity)]
        nlinarith [mul_nonneg hSquares hr.le,
          mul_nonneg (show 0 ≤ 3 * r - 6 * M by linarith) (sq_nonneg M)]
      have hRatio : M ^ 2 * (r + 6 * M) / r ^ 3 ≤ 1 :=
        (div_le_one (pow_pos hr 3)).mpr hScale
      have hFactor :
          (v τ 1) ^ 2 = B * (r - 3 * M) ^ 2 * (M ^ 2 * (r + 6 * M) / r ^ 3) := by
        calc
          _ = peak - schwarzschildVeff M 0 L r := by
            have h := hRadial τ hτ
            rw [hCritical] at h
            change (v τ 1) ^ 2 + schwarzschildVeff M 0 L r = peak at h
            linarith
          _ = L ^ 2 * (r - 3 * M) ^ 2 * (r + 6 * M) / (27 * M ^ 2 * r ^ 3) :=
            hDeficit τ hτ
          _ = _ := by
            dsimp [B]
            field_simp [hM.ne', hr.ne'] <;> ring
      calc
        _ = B * (r - 3 * M) ^ 2 * (M ^ 2 * (r + 6 * M) / r ^ 3) := hFactor
        _ ≤ B * (r - 3 * M) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hRatio (mul_nonneg hB (sq_nonneg _))
        _ = _ := mul_one _
    let gap (τ : ℝ) := q τ 1 - 3 * M
    let weight (τ : ℝ) := Real.exp (2 * C * (τ - τ₀))
    let F (τ : ℝ) := weight τ * gap τ ^ 2
    have hF (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
        HasDerivAt F (2 * weight τ * (C * gap τ ^ 2 + gap τ * v τ 1)) τ := by
      have hW : HasDerivAt weight (weight τ * (2 * C)) τ := by
        simpa only [mul_one] using (((hasDerivAt_id' τ).sub_const τ₀).const_mul (2 * C)).exp
      have hG : HasDerivAt gap (v τ 1) τ := (hRadiusD τ hτ).sub_const (3 * M)
      refine (hW.mul (hG.pow 2)).congr_deriv ?_
      simp only [Pi.pow_apply]
      ring
    have hSlope (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
        0 ≤ 2 * weight τ * (C * gap τ ^ 2 + gap τ * v τ 1) := by
      apply mul_nonneg (by dsimp [weight]; positivity)
      have hS : (v τ 1) ^ 2 ≤ B * gap τ ^ 2 := hSpeed τ hτ
      have hBS : 0 ≤ B * gap τ ^ 2 := mul_nonneg hB (sq_nonneg _)
      rw [hC]
      nlinarith [sq_nonneg (gap τ + v τ 1), sq_nonneg (gap τ)]
    have hMono : MonotoneOn F (Icc τ₀ τ₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun τ hτ => (hF τ hτ).continuousAt.continuousWithinAt
      · exact fun τ hτ => (hF τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
      · intro τ hτ
        have hτ' := interior_subset hτ
        rw [(hF τ hτ').deriv]
        exact hSlope τ hτ'
    have hCompare (τ : ℝ) (hτ : τ ∈ Icc τ₀ τ₁) :
        (q τ₀ 1 - 3 * M) ^ 2 ≤ weight τ * (q τ 1 - 3 * M) ^ 2 := by
      have h := hMono (left_mem_Icc.mpr hInterval.le) hτ hτ.1
      simpa [F, weight, gap] using h
    refine ⟨hCompare, ?_⟩
    intro hStart
    apply hNoCross _ hStart
    intro τ hτ hEq
    have hCmp := hCompare τ hτ
    rw [hEq, sub_self] at hCmp
    simp at hCmp
    exact (sub_ne_zero.mpr hStart.ne') hCmp

end Coelestis.GeneralRelativity
