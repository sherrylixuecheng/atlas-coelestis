import CoelestisStatements.Elasticity.KelvinWeightedSurfaceTraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EA-21 · Annular Kelvin traction and radial test work

Consider an annulus 0 < a < ‖x‖ < b in three-dimensional Euclidean space.
The quantity integrated in the bulk is the Kelvin Lamé traction contracted
with the outward radial normal, multiplied by a scalar test and a radial weight.
The polar decomposition of Lebesgue measure turns it into the radius integral
of the same weighted sphere flux. For a radial derivative weight, the exact
constant-test resultant reduces this integral to the difference of endpoint
values of the radial test.

This identity concerns contraction with the radial normal. The annular
integration-by-parts formula against an arbitrary test gradient is a separate
statement.
-/

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped Pointwise ENNReal

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => sphere (0 : E₃) 1
local notation "ω₂" => Measure.toSphere (volume : Measure E₃)

/-- The Kelvin traction component at a point contracted with the outward radial normal. -/
noncomputable def kelvinRadialTraction (μ lam ν : ℝ) (F : Fin 3 → ℝ)
    (x : E₃) (i : Fin 3) : ℝ :=
  kelvinSphereTraction μ lam ν ‖x‖ F (fun j => (‖x‖⁻¹ • x) j) i

/-- Polar integration of the radially contracted, weighted Kelvin traction on an annulus. -/
theorem kelvin_annular_weighted_traction (μ lam ν a b : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (q : ℝ → ℝ) (hq : Continuous q) (φ : E₃ → ℝ) (hφ : Continuous φ) (i : Fin 3) :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b,
      q ‖x‖ * kelvinRadialTraction μ lam ν F x i * φ x) =
      ∫ r in Ioo a b, q r * kelvinWeightedSurfaceFlux μ lam ν r F φ i := by
  sorry

/-- The radial test work is the source component times the negative radial endpoint change. -/
theorem kelvin_annular_radial_work (μ lam ν a b : ℝ) (F : Fin 3 → ℝ)
    (hμ : 0 < μ) (hν : ν < 1 / 2) (ha : 0 < a) (hab : a < b)
    (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (ψ q : ℝ → ℝ) (hψ : ContinuousOn ψ (Icc a b)) (hq : Continuous q)
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt ψ (q r) r) (i : Fin 3) :
    (∫ x in (fun x : E₃ => ‖x‖) ⁻¹' Ioo a b,
      q ‖x‖ * kelvinRadialTraction μ lam ν F x i) =
      -F i * (ψ b - ψ a) := by
  sorry

end Coelestis.Elasticity
