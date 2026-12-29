import CoelestisStatements.ContinuumMechanics.CauchyTetrahedronDegenerateNormals
import CoelestisStatements.ContinuumMechanics.CauchyShrinkingCubeTorque
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# FL-04 · Cauchy traction from a physical tetrahedral integral balance

The faces of the coordinate-intercept tetrahedron are parametrized by affine charts on
the planar unit triangle. Each surface integral has the corresponding constant Euclidean
area Jacobian. The residual force is a volume integral of bounded body force minus inertia
on the homothetic tetrahedron. Lebesgue volume scaling bounds the residual by a cubic
term, while continuity of traction gives the face limits after division by the squared
scale. Continuity in the normal extends the resulting equation across coordinate planes
and gives action and reaction on coordinate faces. The shrinking-cube angular balance
then supplies the vanishing local traction couple and the symmetry of stress.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix Pointwise Topology

namespace Coelestis.ContinuumMechanics

/-- The closed reference triangle for the affine charts of all four faces. -/
def cauchyTriangle : Set (Fin 2 → ℝ) :=
  Icc 0 1 ∩ {u | u 0 + u 1 ≤ 1}

/-- Reference face charts at intercept-plane offset one. -/
noncomputable def cauchyTetraFaceChart (n : Fin 3 → ℝ) (face : Option (Fin 3))
    (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  let v := cauchyTetraIntercept n 1
  match face with
  | none => v 0 + u 0 • (v 1 - v 0) + u 1 • (v 2 - v 0)
  | some i => u 0 • (![v 2, v 0, v 1] i) + u 1 • (![v 1, v 2, v 0] i)

/-- Outward face normals, for a unit inclined normal with nonzero components. -/
noncomputable def cauchyTetraOutwardNormal (n : Fin 3 → ℝ) :
    Option (Fin 3) → Fin 3 → ℝ
  | none => n
  | some i => if 0 ≤ n i then -cauchyAxis i else cauchyAxis i

/-- The translated tetrahedron with intercept-plane offset ε. -/
noncomputable def cauchyTetraRegion (x n : Fin 3 → ℝ) (ε : ℝ) : Set (Fin 3 → ℝ) :=
  (fun q => x + ε • q) '' convexHull ℝ (insert 0 (range (cauchyTetraIntercept n 1)))

/-- Traction integrated over a physical face using its affine chart. The area
Jacobian is the norm of the cross product of the two chart derivatives. -/
noncomputable def cauchyTetraSurfaceForce
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x n : Fin 3 → ℝ) (ε : ℝ) (face : Option (Fin 3)) : Fin 3 → ℝ :=
  (2 * cauchyTetraFaceArea n ε face) •
    (∫ u in cauchyTriangle, traction (cauchyTetraOutwardNormal n face)
      (x + ε • cauchyTetraFaceChart n face u))

/-- The integrated linear momentum balance on actual tetrahedra gives the local
force identity for a nondegenerate inclined normal. The density is the net force
per volume, including the inertial term. -/
theorem cauchy_local_force_of_tetrahedron_integrals
    (x n : Fin 3 → ℝ) (hunit : (∑ i, n i ^ 2) = 1) (hn : ∀ i, n i ≠ 0)
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hSpace : ∀ m, Continuous (traction m))
    (density : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (B : ℝ)
    (hDensity : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn density (cauchyTetraRegion x n ε) ∧
      ∀ y ∈ cauchyTetraRegion x n ε, ‖density y‖ ≤ B)
    (hBalance : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑ j, cauchyTetraSurfaceForce traction x n ε j) +
        (∫ y in cauchyTetraRegion x n ε, density y) = 0) :
    traction n x + ∑ i, |n i| • traction (cauchyTetraOutwardNormal n (some i)) x = 0 := by
  sorry

/-- The linear momentum balances determine a unique symmetric Cauchy stress at
the test point with continuous traction and an angular balance on shrinking
centred cubes. Coordinate action and reaction and the vanishing local traction
couple are derived. -/
theorem cauchy_stress_of_tetrahedron_integrals
    (x : Fin 3 → ℝ)
    (traction : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hSpace : ∀ m, Continuous (traction m))
    (hNormal : ContinuousOn (fun m => traction m x) {m | (∑ i, m i ^ 2) = 1})
    (density : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (B : ℝ)
    (hDensity : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → (∀ i, n i ≠ 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn density (cauchyTetraRegion x n ε) ∧
      ∀ y ∈ cauchyTetraRegion x n ε, ‖density y‖ ≤ B)
    (hBalance : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → (∀ i, n i ≠ 0) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (∑ j, cauchyTetraSurfaceForce traction x n ε j) +
          (∫ y in cauchyTetraRegion x n ε, density y) = 0)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    (qPos qNeg : Fin 3 → K → (Fin 3 → ℝ))
    (hqPos : ∀ i, Continuous (qPos i)) (hqNeg : ∀ i, Continuous (qNeg i))
    (hPos : ∀ i, (∫ y, qPos i y ∂μ) = cauchyAxis i)
    (hNeg : ∀ i, (∫ y, qNeg i y ∂μ) = -cauchyAxis i)
    (bodyMoment : ℝ → (Fin 3 → ℝ)) (M : ℝ)
    (hBodyMoment : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖bodyMoment ε‖ ≤ M * ε ^ 4)
    (hAngular : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (4 * ε ^ 3) • (∑ i, (
        (∫ y, qPos i y ⨯₃ traction (cauchyAxis i) (x + ε • qPos i y) ∂μ) +
        (∫ y, qNeg i y ⨯₃ traction (-cauchyAxis i) (x + ε • qNeg i y) ∂μ))) +
        bodyMoment ε = 0) :
    ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
      σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = traction n x := by
  sorry

end Coelestis.ContinuumMechanics
