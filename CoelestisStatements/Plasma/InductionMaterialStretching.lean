import CoelestisStatements.ContinuumMechanics.EulerVorticityStretching

/-!
# Material stretching from the ideal-MHD induction equation (PL-06)

For differentiable Cartesian jets of velocity and magnetic field, the
gradient of the cross product is the sum of its two bilinear product terms.
Computing its curl gives the divergence, compression, stretching and
advection terms. With zero magnetic divergence, moving the advection
term to the left gives the material induction law used by the
magnetic Cauchy invariant. A global material flow is not constructed here.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix Coelestis.ContinuumMechanics
open scoped BigOperators Matrix

/-- Spatial gradient of the ideal induction cross product from the product rule. -/
noncomputable def inductionCrossGradient (u B : Fin 3 → ℝ)
    (A C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (((fun k => A k j) ⨯₃ B) + (u ⨯₃ (fun k => C k j))) i

/-- The curl of the induction cross product as stretch, advection and two divergences. -/
theorem induction_curl_cross_identity (u B : Fin 3 → ℝ)
    (A C : Matrix (Fin 3) (Fin 3) ℝ) :
    cartesianCurl (inductionCrossGradient u B A C) =
      A.mulVec B - C.mulVec u + C.trace • u - A.trace • B := by
  sorry

/-- The solenoidal induction law yields the material stretch and compression equation. -/
theorem induction_material_stretching (u B Bt : Fin 3 → ℝ)
    (A C : Matrix (Fin 3) (Fin 3) ℝ) (hSolenoidal : C.trace = 0)
    (hInduction : Bt = cartesianCurl (inductionCrossGradient u B A C)) :
    Bt + C.mulVec u = A.mulVec B - A.trace • B := by
  sorry

end Coelestis.Plasma
