import CoelestisStatements.SoftMatter.FrankEnergyAssembly
import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
import PDE.Spaces.Sobolev.Boundary.Flux.GaussGreen.Scalar

/-!
# Frank saddle-splay boundary flux on a C¹ region (PS-15)

For a director field of class C² near the closure of a bounded open region
with C¹ graph boundary, the volume integral of the saddle-splay density
equals the outward flux of its current. The gradient is the actual Cartesian
derivative of the director. For a unit director and a transverse orthogonally
invariant quadratic density, this yields the integrated Frank energy with
three bulk terms and the saddle-splay surface term.

A smooth cutoff extends the director to a globally C² representative. Mixed
partial symmetry gives the pointwise divergence identity. PDEAtlas's
`SobolevSpace.Boundary.Flux.integral_fderiv_eq_normalFlux` uses codimension-one
Hausdorff surface measure and an outward unit normal independent of the choice of
boundary atlas. The graph hypothesis supplies that atlas via
`HasC1GraphBoundary.c1ExtensionAtlas`.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory Set
open scoped Topology
open SobolevSpace.Boundary SobolevSpace.Boundary.Geometry.SurfaceMeasure
open SobolevSpace.Trace.C1

namespace Coelestis.SoftMatter

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Actual Cartesian director gradient on Euclidean three-space. -/
noncomputable def frankRegionGradient (n : E → Fin 3 → ℝ) (x : E) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fun y => n y i) x (EuclideanSpace.single j 1)

/-- The flux through the boundary with its intrinsic surface measure and outward orientation. -/
noncomputable def frankRegionFlux {Ω : Set E} (hOpen : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (n : E → Fin 3 → ℝ) : ℝ :=
  letI := hGraph.c1ExtensionAtlas hOpen hBounded
  ∫ x, normalFlux (Ω := Ω)
    (fun y => WithLp.toLp 2 (frankSaddleSplayCurrent (n y) (frankRegionGradient n y))) x
    ∂surfaceMeasure Ω

/-- The Frank saddle-splay density integrates to the oriented boundary flux on a bounded
open region with C¹ graph boundary. -/
theorem frank_saddleSplay_region_flux {Ω U : Set E}
    (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (hGraph : HasC1GraphBoundary Ω) (hU : IsOpen U) (hClosure : closure Ω ⊆ U)
    (n : E → Fin 3 → ℝ) (hn : ContDiffOn ℝ 2 n U) :
    (∫ x in Ω, frankSaddleDensity (frankRegionGradient n x)) =
      frankRegionFlux hOpen hBounded hGraph n := by
  sorry

/-- Integrated Frank energy on a bounded open region with C¹ graph boundary.
An aligned orthogonal frame field exists for the unit director. Every such frame gives the
same integral, with bulk coefficients K₁ = q.ss + q.xx, K₂ = q.tt + q.xx and K₃ = q.ee,
and flux coefficient −2 q.xx. -/
theorem frank_energy_region {Ω U : Set E}
    (hOpen : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (hGraph : HasC1GraphBoundary Ω) (hU : IsOpen U) (hClosure : closure Ω ⊆ U)
    (n : E → Fin 3 → ℝ) (hn : ContDiffOn ℝ 2 n U)
    (hUnit : ∀ x ∈ Ω, n x ⬝ᵥ n x = 1)
    (q : FrankQuadraticCoefficients) (hInvariant : FrankAlignedOrthogonalInvariant q) :
    (∃ R : E → Matrix (Fin 3) (Fin 3) ℝ,
      ∀ x ∈ Ω, R x * (R x)ᵀ = 1 ∧ R x *ᵥ Pi.single 2 1 = n x) ∧
    ∀ R : E → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ x ∈ Ω, R x * (R x)ᵀ = 1 ∧ R x *ᵥ Pi.single 2 1 = n x) →
      (∫ x in Ω, frankAlignedDensity q ((R x)ᵀ * frankRegionGradient n x * R x)) =
        (∫ x in Ω, (q.ss + q.xx) * (frankRegionGradient n x).trace ^ 2 +
          (q.tt + q.xx) * frankTwistSq (n x) (frankRegionGradient n x) +
          q.ee * frankBendSq (n x) (frankRegionGradient n x)) -
        2 * q.xx * frankRegionFlux hOpen hBounded hGraph n := by
  sorry

end Coelestis.SoftMatter
