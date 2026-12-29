import CoelestisStatements.Elasticity.EdgeAiryStress
import CoelestisStatements.Elasticity.EdgeDislocationHookeStress
import CoelestisStatements.Elasticity.EdgeDislocationEnergy

/-!
# EA-20 · Equilibrium of the edge-dislocation stress field off the core

Setting: isotropic infinitesimal linear elasticity, plane strain, an infinite
body containing a straight edge dislocation along the z-axis with Burgers
vector (b, 0, 0). With C = μ b / (2π (1 − ν)) the classical in-plane stress is

  σxx = −C y (3x² + y²)/ρ²,  σyy = C y (x² − y²)/ρ²,  σxy = C x (x² − y²)/ρ²,

with ρ = x² + y². The formulas are total functions on ℝ², and every statement
about them assumes (x, y) ≠ (0, 0), i.e. holds off the dislocation line.

What this module proves:
* `edgeStress_equilibrium`: ∂σxx/∂x + ∂σxy/∂y = 0 and ∂σxy/∂x + ∂σyy/∂y = 0
  at every (x, y) ≠ (0, 0), with partial derivatives written as `deriv` of the
  partial maps, as in the EA-20 drafts. There are no body forces, and the
  out-of-plane components do not enter because nothing depends on z.
* `edgeAiryXY_stress`: the field is the Airy stress of φ = −(C/2) y log ρ
  (σxx = ∂²φ/∂y², σyy = ∂²φ/∂x², σxy = −∂²φ/∂x∂y) on ℝ² ∖ {0};
  `edgeAiryXY_polar` identifies φ with the polar Airy function −C r log r sin θ
  of `EdgeAiryStress`, and `edgeStress_polar` rotates the Cartesian field to
  σrr = σθθ = −C sin θ / r and σrθ = C cos θ / r, the profile used by EA-37.
* `edgeHookeStress_equilibrium`: the stress obtained from the charted Volterra
  displacement by Hooke's law (`EdgeDislocationHookeStress`) is itself in
  equilibrium at every point with x ≠ 0 and y ≠ 0. That draft computes the
  displacement gradient only off both axes, so this is the largest domain on
  which the Hooke stress is identified with the explicit field; the explicit
  field is its smooth extension to ℝ² ∖ {0}.
* `edgeDislocation_assembly`: the reading of EA-20 fixed on 2026-12-18
  (Burgers displacement jump, Hooke's law, equilibrium off the core and the
  logarithmic line energy of EA-37), together with the Airy representation,
  in one statement.

Proof sketch: explicit `HasDerivAt` computations of the four partial
derivatives, then `field_simp` and `ring`. The Hooke stress agrees with the
explicit field on a neighbourhood of each point off the axes, so their
derivatives agree there.

Assumptions: 0 < μ (for the energy) and ν < 1/2 (so the Lamé constant
2μν/(1 − 2ν) is defined). Not covered: the core region (the field is singular
on the line and no core model is given), finite bodies and free surfaces,
image forces, anisotropy, mixed dislocations, and the derivation of the field
from the dislocation boundary-value problem or its uniqueness.

Catalogue id: EA-20 (with EA-37 for the line energy).
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Filter
open scoped Topology

/-- Classical normal stress σxx of a straight edge dislocation, C = μ b / (2π (1 − ν)). -/
noncomputable def edgeStressXX (C x y : ℝ) : ℝ :=
  -C * y * (3 * x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Classical normal stress σyy of a straight edge dislocation. -/
noncomputable def edgeStressYY (C x y : ℝ) : ℝ :=
  C * y * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Classical shear stress σxy of a straight edge dislocation. -/
noncomputable def edgeStressXY (C x y : ℝ) : ℝ :=
  C * x * (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2

/-- Cartesian Airy function −(C/2) y log(x² + y²), equal to −C r log r sin θ. -/
noncomputable def edgeAiryXY (C x y : ℝ) : ℝ :=
  -C / 2 * y * Real.log (x ^ 2 + y ^ 2)

/-- Equilibrium off the core: the divergence of the edge-dislocation stress
vanishes at every point (x, y) ≠ (0, 0). -/
theorem edgeStress_equilibrium (C x y : ℝ) (hxy : (x, y) ≠ (0, 0)) :
    deriv (fun s => edgeStressXX C s y) x + deriv (fun t => edgeStressXY C x t) y = 0 ∧
      deriv (fun s => edgeStressXY C s y) x + deriv (fun t => edgeStressYY C x t) y = 0 := by
  sorry

/-- The edge stress is the Airy stress of `edgeAiryXY` on ℝ² ∖ {0}. -/
theorem edgeAiryXY_stress (C x y : ℝ) (hxy : (x, y) ≠ (0, 0)) :
    deriv (deriv (fun t => edgeAiryXY C x t)) y = edgeStressXX C x y ∧
      deriv (deriv (fun s => edgeAiryXY C s y)) x = edgeStressYY C x y ∧
      -deriv (fun t => deriv (fun s => edgeAiryXY C s t) x) y = edgeStressXY C x y := by
  sorry

/-- In polar coordinates the Cartesian Airy function is the polar one of `EdgeAiryStress`. -/
theorem edgeAiryXY_polar (C r θ : ℝ) :
    edgeAiryXY C (r * Real.cos θ) (r * Real.sin θ) = edgeAiry C r θ := by
  sorry

/-- Rotating the Cartesian field to polar axes gives σrr = σθθ = −C sin θ / r
and σrθ = C cos θ / r, the profile of `EdgeAiryStress` and EA-37. -/
theorem edgeStress_polar (C r θ : ℝ) (hr : 0 < r) :
    Real.cos θ ^ 2 * edgeStressXX C (r * Real.cos θ) (r * Real.sin θ) +
        Real.sin θ ^ 2 * edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) +
        2 * Real.sin θ * Real.cos θ * edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      -C * Real.sin θ / r ∧
    Real.sin θ ^ 2 * edgeStressXX C (r * Real.cos θ) (r * Real.sin θ) +
        Real.cos θ ^ 2 * edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) -
        2 * Real.sin θ * Real.cos θ * edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      -C * Real.sin θ / r ∧
    (edgeStressYY C (r * Real.cos θ) (r * Real.sin θ) -
          edgeStressXX C (r * Real.cos θ) (r * Real.sin θ)) * Real.sin θ * Real.cos θ +
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) * edgeStressXY C (r * Real.cos θ) (r * Real.sin θ) =
      C * Real.cos θ / r := by
  sorry

/-- σxx from isotropic Hooke's law (Lamé constant 2μν/(1 − 2ν)) applied to the
displacement gradient of the charted Volterra displacement. -/
noncomputable def edgeHookeStressXX (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (fun s => edgeDisplacementX b ν s y) x +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σyy from Hooke's law applied to the charted displacement. -/
noncomputable def edgeHookeStressYY (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (edgeDisplacementY b ν x) y +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σxy = 2μ εxy from Hooke's law applied to the charted displacement. -/
noncomputable def edgeHookeStressXY (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ((deriv (edgeDisplacementX b ν x) y +
    deriv (fun s => edgeDisplacementY b ν s y) x) / 2)

/-- Out-of-plane σzz = λ (εxx + εyy) required by plane strain. -/
noncomputable def edgeHookeStressZZ (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ν / (1 - 2 * ν) *
    (deriv (fun s => edgeDisplacementX b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- Restatement of `edge_displacement_Hooke_stress` with named stress components. -/
theorem edgeHookeStress_eq (μ b ν x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hν : ν < 1 / 2) :
    edgeHookeStressXX μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressYY μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressXY μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressZZ μ b ν x y =
        -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2) := by
  sorry

/-- The Hooke stress of the charted displacement is in equilibrium off both axes. -/
theorem edgeHookeStress_equilibrium (μ b ν x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hν : ν < 1 / 2) :
    deriv (fun s => edgeHookeStressXX μ b ν s y) x +
        deriv (fun t => edgeHookeStressXY μ b ν x t) y = 0 ∧
      deriv (fun s => edgeHookeStressXY μ b ν s y) x +
        deriv (fun t => edgeHookeStressYY μ b ν x t) y = 0 := by
  sorry

/-- EA-20 in the reading fixed on 2026-12-18: the classical explicit field of a
straight edge dislocation satisfies the Burgers displacement jump, Hooke's law,
the Airy representation, equilibrium off the core and the logarithmic line energy. -/
theorem edgeDislocation_assembly (μ b ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) :
    -- Burgers displacement jump across the cut on the negative x-axis
    (∀ x : ℝ, x < 0 →
      Tendsto (edgeDisplacementX b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
        Tendsto (edgeDisplacementX b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
        ContinuousAt (edgeDisplacementY b ν x) 0) ∧
    -- Hooke's law applied to the displacement gives the classical stress off the axes
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      edgeHookeStressXX μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressYY μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressXY μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressZZ μ b ν x y =
          -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2)) ∧
    -- the classical stress is the Airy stress of -(C/2) y log(x² + y²) off the core
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (deriv (fun t => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) x t)) y =
          edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        deriv (deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s y)) x =
          edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        -deriv (fun t => deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s t) x) y =
          edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y) ∧
    -- in polar coordinates: the same Airy function, its polar stresses, and the rotated field
    (∀ r θ : ℝ, 0 < r →
      edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) =
          edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r θ ∧
        (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ) r / r +
              deriv (deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r)) θ / r ^ 2 =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          deriv (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ)) r =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          -deriv (fun s => deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s) θ / s) r =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r) ∧
        (Real.cos θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.sin θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          Real.sin θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.cos θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) -
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          (edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) -
                edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                  (r * Real.cos θ) (r * Real.sin θ)) * Real.sin θ * Real.cos θ +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r)) ∧
    -- equilibrium off the core, for the explicit field and for the Hooke stress itself
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (fun s => edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0 ∧
        deriv (fun s => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      deriv (fun s => edgeHookeStressXX μ b ν s y) x +
          deriv (fun t => edgeHookeStressXY μ b ν x t) y = 0 ∧
        deriv (fun s => edgeHookeStressXY μ b ν s y) x +
          deriv (fun t => edgeHookeStressYY μ b ν x t) y = 0) ∧
    -- line energy between a core cutoff r₀ and an outer radius R
    (∀ r₀ R : ℝ, 0 < r₀ → r₀ ≤ R →
      (∫ r in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * edgeDislocationEnergyDensity μ b ν r θ) =
        μ * b ^ 2 / (4 * Real.pi * (1 - ν)) * Real.log (R / r₀)) := by
  sorry

/-! ## Single-cut Volterra displacement (EA-20, EA-55) -/

/-- σxx from isotropic Hooke's law (Lamé constant 2μν/(1 − 2ν)) applied to the
displacement gradient of the Volterra displacement. -/
noncomputable def edgeHookeStressXX_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (fun s => edgeDisplacementX_singleCut b ν s y) x +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX_singleCut b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σyy from Hooke's law applied to the Volterra displacement. -/
noncomputable def edgeHookeStressYY_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * deriv (edgeDisplacementY b ν x) y +
    2 * μ * ν / (1 - 2 * ν) *
      (deriv (fun s => edgeDisplacementX_singleCut b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- σxy = 2μ εxy from Hooke's law applied to the Volterra displacement. -/
noncomputable def edgeHookeStressXY_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ((deriv (edgeDisplacementX_singleCut b ν x) y +
    deriv (fun s => edgeDisplacementY b ν s y) x) / 2)

/-- Out-of-plane σzz = λ (εxx + εyy) required by plane strain. -/
noncomputable def edgeHookeStressZZ_singleCut (μ b ν x y : ℝ) : ℝ :=
  2 * μ * ν / (1 - 2 * ν) *
    (deriv (fun s => edgeDisplacementX_singleCut b ν s y) x + deriv (edgeDisplacementY b ν x) y)

/-- Restatement of `edge_displacement_Hooke_stress_singleCut` with named stress components. -/
theorem edgeHookeStress_eq_singleCut (μ b ν x y : ℝ) (hcut : 0 < x ∨ y ≠ 0) (hν : ν < 1 / 2) :
    edgeHookeStressXX_singleCut μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressYY_singleCut μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressXY_singleCut μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
      edgeHookeStressZZ_singleCut μ b ν x y =
        -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2) := by
  sorry

/-- The Hooke stress of the Volterra displacement is in equilibrium off the cut. -/
theorem edgeHookeStress_equilibrium_singleCut (μ b ν x y : ℝ) (hcut : 0 < x ∨ y ≠ 0)
    (hν : ν < 1 / 2) :
    deriv (fun s => edgeHookeStressXX_singleCut μ b ν s y) x +
        deriv (fun t => edgeHookeStressXY_singleCut μ b ν x t) y = 0 ∧
      deriv (fun s => edgeHookeStressXY_singleCut μ b ν s y) x +
        deriv (fun t => edgeHookeStressYY_singleCut μ b ν x t) y = 0 := by
  sorry

/-- EA-20 in the reading fixed on 2026-12-18: the classical explicit field of a
straight edge dislocation satisfies the Burgers displacement jump, Hooke's law,
the Airy representation, equilibrium off the core and the logarithmic line energy. -/
theorem edgeDislocation_assembly_singleCut (μ b ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) :
    -- Burgers displacement jump across the cut on the negative x-axis
    (∀ x : ℝ, x < 0 →
      Tendsto (edgeDisplacementX_singleCut b ν x) (𝓝[>] 0) (𝓝 (b / 2)) ∧
        Tendsto (edgeDisplacementX_singleCut b ν x) (𝓝[<] 0) (𝓝 (-b / 2)) ∧
        ContinuousAt (edgeDisplacementY b ν x) 0) ∧
    -- off the cut the displacement is continuous (no jump across the positive x-axis)
    (∀ x y : ℝ, 0 < x ∨ y ≠ 0 →
      ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementX_singleCut b ν p.1 p.2) (x, y) ∧
        ContinuousAt (fun p : ℝ × ℝ => edgeDisplacementY b ν p.1 p.2) (x, y)) ∧
    -- Hooke's law applied to the displacement gives the classical stress off the cut
    (∀ x y : ℝ, 0 < x ∨ y ≠ 0 →
      edgeHookeStressXX_singleCut μ b ν x y = edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressYY_singleCut μ b ν x y = edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressXY_singleCut μ b ν x y = edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        edgeHookeStressZZ_singleCut μ b ν x y =
          -2 * ν * (μ * b / (2 * Real.pi * (1 - ν))) * y / (x ^ 2 + y ^ 2)) ∧
    -- the classical stress is the Airy stress of -(C/2) y log(x² + y²) off the core
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (deriv (fun t => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) x t)) y =
          edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        deriv (deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s y)) x =
          edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x y ∧
        -deriv (fun t => deriv (fun s => edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) s t) x) y =
          edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x y) ∧
    -- in polar coordinates: the same Airy function, its polar stresses, and the rotated field
    (∀ r θ : ℝ, 0 < r →
      edgeAiryXY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) =
          edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r θ ∧
        (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ) r / r +
              deriv (deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) r)) θ / r ^ 2 =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          deriv (deriv (fun s => edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s θ)) r =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          -deriv (fun s => deriv (edgeAiry (μ * b / (2 * Real.pi * (1 - ν))) s) θ / s) r =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r) ∧
        (Real.cos θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.sin θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          Real.sin θ ^ 2 * edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) +
              Real.cos θ ^ 2 * edgeStressYY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) -
              2 * Real.sin θ * Real.cos θ * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            -(μ * b / (2 * Real.pi * (1 - ν))) * Real.sin θ / r ∧
          (edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) (r * Real.cos θ) (r * Real.sin θ) -
                edgeStressXX (μ * b / (2 * Real.pi * (1 - ν)))
                  (r * Real.cos θ) (r * Real.sin θ)) * Real.sin θ * Real.cos θ +
              (Real.cos θ ^ 2 - Real.sin θ ^ 2) * edgeStressXY (μ * b / (2 * Real.pi * (1 - ν)))
                (r * Real.cos θ) (r * Real.sin θ) =
            μ * b / (2 * Real.pi * (1 - ν)) * Real.cos θ / r)) ∧
    -- equilibrium off the core for the explicit field, and off the cut for the Hooke stress
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      deriv (fun s => edgeStressXX (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0 ∧
        deriv (fun s => edgeStressXY (μ * b / (2 * Real.pi * (1 - ν))) s y) x +
          deriv (fun t => edgeStressYY (μ * b / (2 * Real.pi * (1 - ν))) x t) y = 0) ∧
    (∀ x y : ℝ, 0 < x ∨ y ≠ 0 →
      deriv (fun s => edgeHookeStressXX_singleCut μ b ν s y) x +
          deriv (fun t => edgeHookeStressXY_singleCut μ b ν x t) y = 0 ∧
        deriv (fun s => edgeHookeStressXY_singleCut μ b ν s y) x +
          deriv (fun t => edgeHookeStressYY_singleCut μ b ν x t) y = 0) ∧
    -- line energy between a core cutoff r₀ and an outer radius R
    (∀ r₀ R : ℝ, 0 < r₀ → r₀ ≤ R →
      (∫ r in r₀..R, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * edgeDislocationEnergyDensity μ b ν r θ) =
        μ * b ^ 2 / (4 * Real.pi * (1 - ν)) * Real.log (R / r₀)) := by
  sorry

end Coelestis.Elasticity
