import CoelestisStatements.Elasticity.EdgeDislocationDisplacementJump

/-!
# EA-20 · Hooke stress of the edge-dislocation displacement

Differentiate the charted Volterra displacement off the cut. Its
locally constant angle offset has zero gradient. Infinitesimal isotropic
plane strain gives the Cartesian edge stress with the classical prefactor,
including the out-of-plane normal stress. The displacement formula is the
input; core mechanics and existence of the displacement from boundary
conditions are outside this calculation.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.Elasticity

/-- Applying isotropic Hooke's law to the displacement gradient yields the
classical Cartesian normal and shear stresses in plane strain. -/
theorem edge_displacement_Hooke_stress (μ b ν x y : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hν : ν < 1 / 2) :
    let εxx := deriv (fun s => edgeDisplacementX b ν s y) x
    let εyy := deriv (edgeDisplacementY b ν x) y
    let εxy := (deriv (edgeDisplacementX b ν x) y +
      deriv (fun s => edgeDisplacementY b ν s y) x) / 2
    let «λ» := 2 * μ * ν / (1 - 2 * ν)
    let C := μ * b / (2 * Real.pi * (1 - ν))
    let r := x ^ 2 + y ^ 2
    2 * μ * εxx + «λ» * (εxx + εyy) = -C * y * (3 * x ^ 2 + y ^ 2) / r ^ 2 ∧
    2 * μ * εyy + «λ» * (εxx + εyy) = C * y * (x ^ 2 - y ^ 2) / r ^ 2 ∧
    2 * μ * εxy = C * x * (x ^ 2 - y ^ 2) / r ^ 2 ∧
    «λ» * (εxx + εyy) = -2 * ν * C * y / r := by
  sorry

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

/-- Applying isotropic Hooke's law to the displacement gradient yields the
classical Cartesian normal and shear stresses in plane strain. -/
theorem edge_displacement_Hooke_stress_singleCut (μ b ν x y : ℝ)
    (hcut : 0 < x ∨ y ≠ 0) (hν : ν < 1 / 2) :
    let εxx := deriv (fun s => edgeDisplacementX_singleCut b ν s y) x
    let εyy := deriv (edgeDisplacementY b ν x) y
    let εxy := (deriv (edgeDisplacementX_singleCut b ν x) y +
      deriv (fun s => edgeDisplacementY b ν s y) x) / 2
    let «λ» := 2 * μ * ν / (1 - 2 * ν)
    let C := μ * b / (2 * Real.pi * (1 - ν))
    let r := x ^ 2 + y ^ 2
    2 * μ * εxx + «λ» * (εxx + εyy) = -C * y * (3 * x ^ 2 + y ^ 2) / r ^ 2 ∧
    2 * μ * εyy + «λ» * (εxx + εyy) = C * y * (x ^ 2 - y ^ 2) / r ^ 2 ∧
    2 * μ * εxy = C * x * (x ^ 2 - y ^ 2) / r ^ 2 ∧
    «λ» * (εxx + εyy) = -2 * ν * C * y / r := by
  sorry

end Coelestis.Elasticity
