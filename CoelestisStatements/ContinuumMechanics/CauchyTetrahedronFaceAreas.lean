import CoelestisStatements.ContinuumMechanics.CauchyTetrahedralTraction
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Real.Sqrt

/-!
# FL-04 · Area factors of Cauchy's coordinate-intercept tetrahedron

For a unit normal with three nonzero Cartesian components, the plane
n·x = h cuts the three coordinate axes at (h/nᵢ)eᵢ. Together with the
origin these vertices form a tetrahedron, allowing either sign of any
intercept. Compute the half-cross-product vector of each oriented face.
Taking Euclidean lengths gives coordinate-face areas equal to the
inclined-face area times |nᵢ|, and rescaling h multiplies every area by
the square of the scale. These are the geometric factors in the
shrinking-face balance. Degenerate intercepts and the force and torque
balances are separate steps.
-/

set_option autoImplicit false

open scoped Matrix

namespace Coelestis.ContinuumMechanics

/-- The intersection of the plane with one coordinate axis. -/
noncomputable def cauchyTetraIntercept (n : Fin 3 → ℝ) (h : ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  (h / n i) • cauchyAxis i

/-- Oriented area vectors ordered by the inclined face, then the coordinate faces.
The signed vertex orientation is common to all four faces. -/
noncomputable def cauchyTetraFaceVector (n : Fin 3 → ℝ) (h : ℝ)
    (face : Option (Fin 3)) : Fin 3 → ℝ :=
  let v := cauchyTetraIntercept n h
  match face with
  | none => (1 / 2 : ℝ) • ((v 1 - v 0) ⨯₃ (v 2 - v 0))
  | some i => (1 / 2 : ℝ) • ![v 2 ⨯₃ v 1, v 0 ⨯₃ v 2, v 1 ⨯₃ v 0] i

/-- Euclidean triangle area from the half-cross-product vector. -/
noncomputable def cauchyTetraFaceArea (n : Fin 3 → ℝ) (h : ℝ)
    (face : Option (Fin 3)) : ℝ :=
  Real.sqrt (∑ i, cauchyTetraFaceVector n h face i ^ 2)

/-- The four signed area vectors have a common scale determined by the intercepts. -/
theorem cauchy_tetrahedron_face_vectors (n : Fin 3 → ℝ) (h : ℝ)
    (hn : ∀ i, n i ≠ 0) :
    let a := h ^ 2 / (2 * n 0 * n 1 * n 2)
    cauchyTetraFaceVector n h none = a • n ∧
      ∀ i, cauchyTetraFaceVector n h (some i) = (-(a * n i)) • cauchyAxis i := by
  sorry

/-- The inclined face has positive area, and each relative coordinate-face
area is the absolute value of the corresponding normal component. -/
theorem cauchy_tetrahedron_face_area_ratios (n : Fin 3 → ℝ) (h : ℝ)
    (hn : ∀ i, n i ≠ 0) (hunit : (∑ i, n i ^ 2) = 1) (hh : 0 < h) :
    cauchyTetraFaceArea n h none = |h ^ 2 / (2 * n 0 * n 1 * n 2)| ∧
      0 < cauchyTetraFaceArea n h none ∧
      ∀ i, cauchyTetraFaceArea n h (some i) = |n i| * cauchyTetraFaceArea n h none := by
  sorry

/-- Homothetic shrinking multiplies all four areas by the square of the scale. -/
theorem cauchy_tetrahedron_face_area_scale (n : Fin 3 → ℝ) (h ε : ℝ)
    (hn : ∀ i, n i ≠ 0) (hunit : (∑ i, n i ^ 2) = 1)
    (hh : 0 < h) (hε : 0 < ε) (face : Option (Fin 3)) :
    cauchyTetraFaceArea n (ε * h) face = ε ^ 2 * cauchyTetraFaceArea n h face := by
  sorry

end Coelestis.ContinuumMechanics
