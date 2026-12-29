import CoelestisStatements.ContinuumMechanics.CauchyTetrahedralTraction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# FL-67 · The local traction couple from angular balance on a shrinking cube

Coordinates are centred at the test point. The six reference faces are specified by
continuous parametrizations with normalized area and centroids at the signed coordinate
unit vectors. Surface area scales as ε² and the lever arm contributes ε. We assume
angular balance with an order-four body and inertia moment about the centre, plus
action and reaction at the point. In the limit the normalized moments become the
moments of the face centroids. The opposed pairs then give twice the Cauchy couple.
The face geometry and the angular balance are inputs.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Matrix Topology

namespace Coelestis.ContinuumMechanics

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]

/-- The moment on a shrinking face, divided by its area and the scale of the
lever arm, tends to the centroid crossed with the local traction. -/
theorem cauchy_shrinking_face_moment (μ : Measure K) [IsProbabilityMeasure μ]
    (x : Fin 3 → ℝ) (q : K → (Fin 3 → ℝ)) (hq : Continuous q)
    (T : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hT : Continuous T) :
    Tendsto (fun ε : ℝ => ∫ y, q y ⨯₃ T (x + ε • q y) ∂μ)
      (𝓝[>] 0) (𝓝 ((∫ y, q y ∂μ) ⨯₃ T x)) := by
  sorry

/-- Angular balance on homothetic centred cubes with the stated centroid and
body/inertia bounds gives the vanishing local couple of the tetrahedral stress theorem. -/
theorem cauchy_local_couple_from_shrinking_cube (μ : Measure K) [IsProbabilityMeasure μ]
    (x : Fin 3 → ℝ) (qPos qNeg : Fin 3 → K → (Fin 3 → ℝ))
    (hqPos : ∀ i, Continuous (qPos i)) (hqNeg : ∀ i, Continuous (qNeg i))
    (hPos : ∀ i, (∫ y, qPos i y ∂μ) = cauchyAxis i)
    (hNeg : ∀ i, (∫ y, qNeg i y ∂μ) = -cauchyAxis i)
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hCont : ∀ n, Continuous (traction n))
    (hOpp : ∀ i, traction (-cauchyAxis i) x = -traction (cauchyAxis i) x)
    (bodyMoment : ℝ → (Fin 3 → ℝ)) (M : ℝ)
    (hBody : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖bodyMoment ε‖ ≤ M * ε ^ 4)
    (hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (4 * ε ^ 3) • (∑ i, (
        (∫ y, qPos i y ⨯₃ traction (cauchyAxis i) (x + ε • qPos i y) ∂μ) +
        (∫ y, qNeg i y ⨯₃ traction (-cauchyAxis i) (x + ε • qNeg i y) ∂μ))) +
        bodyMoment ε = 0) :
    cauchyTractionCouple (fun n => traction n x) = 0 := by
  sorry

end Coelestis.ContinuumMechanics
