import CoelestisStatements.CondensedMatter.HaldaneExteriorGauge
import CoelestisStatements.CondensedMatter.HaldaneBerryChartCurl
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# CD-14 · Zero integrated occupied curvature in the Haldane exterior

Differentiate the northern chart potential on a smooth periodic unit
texture. Equality of the mixed derivatives connects its actual curl to
the algebraic occupied-projector curvature. An orientation-preserving
rotation moves the excluded pole to the side avoided by the exterior
Haldane texture. Edge cancellation then gives zero flux in both exterior
regions. The winding of the chart transition in the interior remains open.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

local notation "P₂" => ℝ × ℝ

noncomputable def haldanePartial (v : P₂) (f : P₂ → ℝ) (k : P₂) : ℝ :=
  fderiv ℝ f k v

noncomputable def haldaneChartPotential (v : P₂) (X Y Z : P₂ → ℝ) (k : P₂) : ℝ :=
  (X k * haldanePartial v Y k - Y k * haldanePartial v X k) / (2 * (1 + Z k))

noncomputable def haldaneTextureCurvature (X Y Z : P₂ → ℝ) (k : P₂) : ℝ :=
  (haldaneOccupiedCurvature (X k) (Y k) (Z k)
    (haldanePartial (1, 0) X k) (haldanePartial (1, 0) Y k) (haldanePartial (1, 0) Z k)
    (haldanePartial (0, 1) X k) (haldanePartial (0, 1) Y k) (haldanePartial (0, 1) Z k)).re

private theorem haldane_axis_derivative (f : P₂ → ℝ) (k : P₂)
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t => f (t, k.2)) (haldanePartial (1, 0) f k) k.1 ∧
    HasDerivAt (fun t => f (k.1, t)) (haldanePartial (0, 1) f k) k.2 := by
  sorry

private theorem haldane_partial_smooth (v : P₂) (f : P₂ → ℝ) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (haldanePartial v f) := by
  sorry

private theorem haldane_partial_mixed (v w : P₂) (f : P₂ → ℝ) (k : P₂)
    (hf : ContDiff ℝ 2 f) :
    haldanePartial v (haldanePartial w f) k = haldanePartial w (haldanePartial v f) k := by
  sorry

private theorem haldane_potential_smooth (v : P₂) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hp : ∀ k, 1 + Z k ≠ 0) : ContDiff ℝ 1 (haldaneChartPotential v X Y Z) := by
  sorry

private theorem haldane_chart_actual_curl (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1) (hp : ∀ k, 1 + Z k ≠ 0) (k : P₂) :
    haldaneTextureCurvature X Y Z k =
      haldanePartial (1, 0) (haldaneChartPotential (0, 1) X Y Z) k -
      haldanePartial (0, 1) (haldaneChartPotential (1, 0) X Y Z) k := by
  sorry

private theorem haldane_partial_periodic (v d : P₂) (f : P₂ → ℝ) (h : Function.Periodic f d) :
    Function.Periodic (haldanePartial v f) d := by
  sorry

theorem haldane_periodic_texture_zero_flux (T : ℝ) (hT : 0 ≤ T) (X Y Z : P₂ → ℝ)
    (hx : ContDiff ℝ 2 X) (hy : ContDiff ℝ 2 Y) (hz : ContDiff ℝ 2 Z)
    (hu : ∀ k, X k^2 + Y k^2 + Z k^2 = 1) (hp : ∀ k, 1 + Z k ≠ 0)
    (hpx : ∀ d ∈ ({(T, 0), (0, T)} : Set P₂), Function.Periodic X d)
    (hpy : ∀ d ∈ ({(T, 0), (0, T)} : Set P₂), Function.Periodic Y d)
    (hpz : ∀ d ∈ ({(T, 0), (0, T)} : Set P₂), Function.Periodic Z d) :
    (∫ x in (0 : ℝ)..T, ∫ y in (0 : ℝ)..T, haldaneTextureCurvature X Y Z (x, y)) = 0 := by
  sorry

theorem haldane_exterior_zero_berry_flux (m c : ℝ) (hm : 27 * c^2 < m^2) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleY k / haldaneAngleRadius m c k)
        (fun k => haldaneAngleZ m c k / haldaneAngleRadius m c k) (x,y)) = 0 := by
  sorry

end Coelestis.CondensedMatter
