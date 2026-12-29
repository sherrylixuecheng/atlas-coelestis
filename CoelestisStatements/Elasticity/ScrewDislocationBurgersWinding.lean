import CoelestisStatements.Elasticity.ScrewDislocation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# EA-05 · Burgers circulation on general off-core loops

The Volterra straight screw dislocation is represented by its Cartesian
displacement gradient. On any closed C¹ path in the perpendicular plane
that avoids the core, the native gradient circulation is the signed
Burgers parameter times the winding of the path about the core. The
angular lift is obtained by integrating the actual logarithmic derivative
of the path. The proof concerns a straight dislocation and paths avoiding
its core, including paths that cross the branch cut of the displacement.
-/

namespace Coelestis.Elasticity

open Set Filter MeasureTheory unitInterval
open scoped Topology

/-- Additive-circle representatives use the phase of the complex ratio to the
initial point, so both endpoints correspond to phase zero. -/
def ScrewBurgersCircleRep (z : ℝ → ℂ) (p : Path (0 : AddCircle (2 * Real.pi)) 0) : Prop :=
  ∀ t : I, ((AddCircle.toCircle (p t) : Circle) : ℂ) =
    (z t / z 0) / (‖z t / z 0‖ : ℂ)

/-- Circulation of the native Cartesian screw gradient along the complex path,
with its real and imaginary components as the two Cartesian coordinates. -/
noncomputable def screwBurgersCirculation (b : ℝ) (z : ℝ → ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    screwGradX b (z t).re (z t).im * (deriv z t).re +
      screwGradY b (z t).re (z t).im * (deriv z t).im

/-- Exponentiating the integral of the logarithmic derivative gives the ratio
to the initial position on a smooth off-core path. -/
theorem screw_log_derivative_primitive (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z)
    (hNe : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.exp (∫ u in (0 : ℝ)..t, deriv z u / z u) = z t / z 0 := by
  sorry

/-- The closed off-core path admits its unique based circle representation,
and circulation along the actual path equals its topological winding
multiplied by the signed Burgers parameter. -/
theorem screw_burgers_circulation_winding (b : ℝ) (z : ℝ → ℂ) (hz : ContDiff ℝ 1 z)
    (hClosed : z 1 = z 0) (hNe : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) :
    letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
    (∃! p : Path (0 : AddCircle (2 * Real.pi)) 0,
      ScrewBurgersCircleRep z p) ∧
    (∀ p : Path (0 : AddCircle (2 * Real.pi)) 0,
      ScrewBurgersCircleRep z p →
      screwBurgersCirculation b z = b * (AddCircle.windingNumber (.of (.mk p)) : ℝ)) := by
  sorry

end Coelestis.Elasticity
