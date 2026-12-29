import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PDE.Spaces.Sobolev.Boundary.Atlas.Geometric.GraphConstruction
import PDE.Spaces.Sobolev.Boundary.Flux.GaussGreen.Scalar

/-!
# EA-19 · Prandtl torque on a bounded smooth section

For a bounded open plane section with C¹ graph boundary, let the supplied C¹ stress function
`Φ` vanish on the boundary. Its Prandtl shear stresses are `∂₂ Φ` and `-∂₁ Φ`. Their torque,
in the product coordinates of the vendored definition, is twice the integral of `Φ`.

Apply directional Gauss–Green to `x₁ Φ` and `x₂ Φ`. The boundary fluxes vanish, and the product
rules identify the torque density. This result does not construct a stress function solving the
boundary-value problem or address the end conditions of the bar.
-/

set_option autoImplicit false

open MeasureTheory Set
open SobolevSpace.Boundary SobolevSpace.Boundary.Flux
open SobolevSpace.Boundary.Geometry.SurfaceMeasure SobolevSpace.Trace.C1

namespace Coelestis.Elasticity

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "sectionCoords" => (MeasurableEquiv.trans
    (MeasurableEquiv.symm (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
    (MeasurableEquiv.finTwoArrow (α := ℝ)))

/-- A supplied Prandtl function of zero boundary trace has torque `2 ∫ Φ` on a bounded smooth
plane section. -/
theorem prandtl_torque_smooth_section {Ω : Set E} (hOpen : IsOpen Ω)
    (hBounded : Bornology.IsBounded Ω) (hGraph : HasC1GraphBoundary Ω)
    (Φ : E → ℝ) (hΦ : ContDiff ℝ 1 Φ) (hZero : EqOn Φ 0 (frontier Ω)) :
    ContinuumMechanics.Torsion.torque
      (fun x => fderiv ℝ Φ (MeasurableEquiv.symm sectionCoords (x 0, x 1)) (EuclideanSpace.single 1 1))
      (fun x => -fderiv ℝ Φ (MeasurableEquiv.symm sectionCoords (x 0, x 1)) (EuclideanSpace.single 0 1))
      (sectionCoords '' Ω) = 2 * ∫ x in Ω, Φ x := by
  let := hGraph.c1ExtensionAtlas hOpen hBounded
  let basis := fun i : Fin 2 => EuclideanSpace.single i (1 : ℝ)
  let component := fun i : Fin 2 => EuclideanSpace.proj (𝕜 := ℝ) i
  let F := fun i x => component i x * Φ x
  have hDerivative (i : Fin 2) (x : E) :
      fderiv ℝ (F i) x (basis i) =
        Φ x + x i * fderiv ℝ Φ x (basis i) := by
    have hCoord : HasFDerivAt (component i) (component i) x :=
      (component i).hasFDerivAt
    change fderiv ℝ ((component i : E → ℝ) * Φ) x (basis i) = _
    rw [(hCoord.mul ((hΦ.differentiable one_ne_zero x).hasFDerivAt)).fderiv]
    simp [component, basis, add_comm]
  have hF (i : Fin 2) : ContDiff ℝ 1 (F i) :=
    (component i).contDiff.mul hΦ
  have hIntegrable (i : Fin 2) :
      IntegrableOn (fun x => fderiv ℝ (F i) x (basis i)) Ω :=
    (((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
      |>.integrableOn_compact hBounded.isCompact_closure |>.mono_set subset_closure
  have hFlux (i : Fin 2) : (∫ x in Ω, fderiv ℝ (F i) x (basis i)) = 0 := by
    rw [integral_fderiv_eq_normalFlux hGraph (hF i) (basis i)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    have hΦx : Φ x = 0 := hZero hx
    simp [normalFlux_eq_inner _ hx, F, hΦx]
  have hTransport : MeasurePreserving (⇑sectionCoords : E → ℝ × ℝ) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  unfold ContinuumMechanics.Torsion.torque
  rw [hTransport.setIntegral_image_emb (MeasurableEquiv.measurableEmbedding _) _ Ω]
  have hΦIntegrable : IntegrableOn Φ Ω :=
    hΦ.continuous.continuousOn.integrableOn_compact hBounded.isCompact_closure
      |>.mono_set subset_closure
  calc
    _ = ∫ x in Ω, (2 * Φ x -
        (fderiv ℝ (F 0) x (basis 0) + fderiv ℝ (F 1) x (basis 1))) := by
      apply setIntegral_congr_fun hOpen.measurableSet
      intro x _
      change x 0 * -fderiv ℝ Φ (MeasurableEquiv.symm sectionCoords (sectionCoords x)) (basis 0) -
        x 1 * fderiv ℝ Φ (MeasurableEquiv.symm sectionCoords (sectionCoords x)) (basis 1) =
          2 * Φ x - (fderiv ℝ (F 0) x (basis 0) + fderiv ℝ (F 1) x (basis 1))
      rw [MeasurableEquiv.symm_apply_apply, hDerivative 0, hDerivative 1]
      ring
    _ = 2 * ∫ x in Ω, Φ x := by
      have hSum : (∫ x in Ω, fderiv ℝ (F 0) x (basis 0) + fderiv ℝ (F 1) x (basis 1)) = 0 := by
        calc
          _ = (∫ x in Ω, fderiv ℝ (F 0) x (basis 0)) +
              (∫ x in Ω, fderiv ℝ (F 1) x (basis 1)) :=
            integral_add (hIntegrable 0) (hIntegrable 1)
          _ = 0 := by rw [hFlux, hFlux, add_zero]
      calc
        _ = (∫ x in Ω, 2 * Φ x) -
            (∫ x in Ω, fderiv ℝ (F 0) x (basis 0) + fderiv ℝ (F 1) x (basis 1)) :=
          integral_sub (hΦIntegrable.const_mul 2) ((hIntegrable 0).add (hIntegrable 1))
        _ = _ := by rw [hSum, sub_zero, integral_const_mul]

end Coelestis.Elasticity
