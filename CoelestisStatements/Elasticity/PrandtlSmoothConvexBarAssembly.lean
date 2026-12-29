import CoelestisStatements.Elasticity.PrandtlTorqueSmoothSectionAssembly
import CoelestisStatements.Elasticity.PrandtlWarpingReconstruction
import PDE.Spaces.Sobolev.Boundary.Trace.C1.Normal.Vanishing

/-!
# EA-19 · Prandtl data for torsion of a smooth convex bar

A supplied C³ Prandtl stress function that solves the Poisson equation on a
bounded open convex section and vanishes on its C¹ graph boundary yields the
native Saint–Venant torsion displacement on the open cylinder. Its smooth
Prandtl shear representative has zero lateral traction against the native
outward unit normal. The torque of the actual displacement is twice the
integral of the Prandtl function. The reconstruction concerns the interior;
the lateral trace is taken using its smooth stress representative.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory Set SobolevSpace.Boundary SobolevSpace.Trace.C1
open ContinuumMechanics.Korn ContinuumMechanics.Torsion ContinuumMechanics.NavierLame

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V₃" => Fin 3 → ℝ
local notation "sectionCoords" => (MeasurableEquiv.trans
    (MeasurableEquiv.symm (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
    (MeasurableEquiv.finTwoArrow (α := ℝ)))
local notation "e" => fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)

/-- Cross-section projection of the native Cartesian displacement coordinates. -/
noncomputable def prandtlSectionProjection : V₃ →L[ℝ] E₂ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.castSucc)

/-- For supplied Prandtl Poisson data, the reconstructed native bar displacement
is in interior equilibrium, its stress trace is traction-free laterally, and its
actual torque is twice the Prandtl integral. -/
theorem prandtl_smooth_convex_bar {Ω : Set E₂} (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (μ α : ℝ) (hμ : μ ≠ 0) (hα : α ≠ 0) (Φ : E₂ → ℝ) (hΦ : ContDiff ℝ 3 Φ)
    (hZero : EqOn Φ 0 (frontier Ω))
    (hPoisson : ∀ p ∈ Ω,
      fderiv ℝ (fun y => fderiv ℝ Φ y (e 0)) p (e 0) +
        fderiv ℝ (fun y => fderiv ℝ Φ y (e 1)) p (e 1) = -2 * μ * α) :
    ∃ ψ : V₃ → ℝ, ContDiffOn ℝ 3 ψ (prandtlSectionProjection ⁻¹' Ω) ∧
      (∀ x ∈ prandtlSectionProjection ⁻¹' Ω, pd ψ 2 x = 0 ∧ planeLap ψ x = 0 ∧
        2 * μ * strain (disp α ψ) 0 2 x = fderiv ℝ Φ (prandtlSectionProjection x) (e 1) ∧
        2 * μ * strain (disp α ψ) 1 2 x = -fderiv ℝ Φ (prandtlSectionProjection x) (e 0) ∧
        ∀ (lam : ℝ) (i : Fin 3), res lam μ (disp α ψ) i x = 0) ∧
      (letI := hGraph.c1ExtensionAtlas hOpen hBounded
       ∀ p : frontier Ω,
         fderiv ℝ Φ p (e 1) * (outwardUnitNormal (Ω := Ω) p) 0 -
           fderiv ℝ Φ p (e 0) * (outwardUnitNormal (Ω := Ω) p) 1 = 0) ∧
      torque (fun x => 2 * μ * strain (disp α ψ) 0 2 x)
        (fun x => 2 * μ * strain (disp α ψ) 1 2 x) (sectionCoords '' Ω) = 2 * ∫ p in Ω, Φ p := by
  sorry

end Coelestis.Elasticity
