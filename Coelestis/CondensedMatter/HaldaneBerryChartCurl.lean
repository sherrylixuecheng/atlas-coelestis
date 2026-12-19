import Coelestis.CondensedMatter.HaldaneOccupiedCurvature
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CD-14 · Chart curl and cancellation of periodic Berry flux

For a unit Bloch vector and tangent derivatives, the occupied
projector curvature equals the curl formula of the chart potential
with denominator twice one plus the third component. For a globally
periodic potential, the torus integral of the curl is zero by Fubini
and the fundamental theorem of calculus. Applying the integral to
the Haldane exterior gauge requires checking its chart derivatives.
The interior region requires transition winding.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.CondensedMatter

theorem haldane_berry_chart_curl (x y z ax ay az bx by' bz : ℝ)
    (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hchart : 1 + z ≠ 0)
    (ha : x * ax + y * ay + z * az = 0) (hb : x * bx + y * by' + z * bz = 0) :
    haldaneOccupiedCurvature x y z ax ay az bx by' bz =
      ((ax * by' - ay * bx) / (1 + z) +
        ((x * ay - y * ax) * bz - (x * by' - y * bx) * az) /
          (2 * (1 + z) ^ 2) : ℝ) := by
  rw [haldane_occupied_curvature_formula]
  apply congrArg (fun t : ℝ => (t : ℂ))
  let J := ax * by' - ay * bx
  let S := x * (ay * bz - az * by') + y * (az * bx - ax * bz) + z * J
  have hz : z * S = J := by
    dsimp [S, J]
    linear_combination
      (ax * by' - ay * bx) * hunit +
      (y * bx - x * by') * ha + (x * ay - y * ax) * hb
  have hN : (x * ay - y * ax) * bz - (x * by' - y * bx) * az =
      S - z * J := by
    dsimp [S, J]
    ring
  change S / 2 = J / (1 + z) +
    ((x * ay - y * ax) * bz - (x * by' - y * bx) * az) / (2 * (1 + z) ^ 2)
  rw [hN, ← hz]
  field_simp [hchart] <;> ring

/-- Opposite edges of the fundamental rectangle cancel for a global potential. -/
theorem haldane_periodic_curl_integral (T : ℝ) (hT : 0 ≤ T)
    (A B D₁ D₂ : ℝ → ℝ → ℝ)
    (hA : ∀ x y, HasDerivAt (A x) (D₂ x y) y)
    (hB : ∀ x y, HasDerivAt (fun t => B t y) (D₁ x y) x)
    (hpA : ∀ x, A x T = A x 0) (hpB : ∀ y, B T y = B 0 y)
    (h₁ : Continuous (Function.uncurry D₁)) (h₂ : Continuous (Function.uncurry D₂)) :
    (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, (D₁ x y - D₂ x y)) = 0 := by
  have hc₁ (x : ℝ) : Continuous (D₁ x) :=
    h₁.comp (continuous_const.prodMk continuous_id)
  have hc₂ (x : ℝ) : Continuous (D₂ x) :=
    h₂.comp (continuous_const.prodMk continuous_id)
  have he₂ (x : ℝ) : (∫ y in (0 : ℝ)..T, D₂ x y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hA x y)
      ((hc₂ x).intervalIntegrable _ _), hpA, sub_self]
  have he₁ (y : ℝ) : (∫ x in (0 : ℝ)..T, D₁ x y) = 0 := by
    have hc : Continuous (fun x => D₁ x y) :=
      h₁.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB x y)
      (hc.intervalIntegrable _ _), hpB, sub_self]
  have hinner (x : ℝ) :
      (∫ y in (0 : ℝ)..T, (D₁ x y - D₂ x y)) = ∫ y in (0 : ℝ)..T, D₁ x y := by
    rw [intervalIntegral.integral_sub ((hc₁ x).intervalIntegrable _ _)
      ((hc₂ x).intervalIntegrable _ _), he₂, sub_zero]
  simp_rw [hinner]
  have hprod : Integrable (Function.uncurry D₁)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (h₁.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  calc
    _ = ∫ x in Ioc 0 T, ∫ y in Ioc 0 T, D₁ x y := by
      simp only [intervalIntegral.integral_of_le hT]
    _ = ∫ y in Ioc 0 T, ∫ x in Ioc 0 T, D₁ x y := integral_integral_swap hprod
    _ = _ := by
      simp_rw [← intervalIntegral.integral_of_le hT, he₁, intervalIntegral.integral_zero]

end Coelestis.CondensedMatter
