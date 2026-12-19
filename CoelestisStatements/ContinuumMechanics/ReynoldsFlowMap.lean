import CoelestisStatements.ContinuumMechanics.MaterialJacobian
import CoelestisStatements.ContinuumMechanics.MaterialVolumeChangeVariables
import CoelestisStatements.ContinuumMechanics.ReynoldsMaterialTransport

/-!
# FL-25 · Reynolds transport from a smooth material flow

The flow solves the velocity equation and is jointly twice continuously
differentiable. Symmetry of its second derivative and differentiation of the
velocity equation in the reference variable give the deformation-gradient
evolution. Jacobi's identity and spatial change of variables yield Reynolds
transport for injective, orientation-preserving material maps under local
integrable domination. Existence of the flow and the domination are inputs.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial gradient of the material map, extracted from its joint derivative. -/
noncomputable def materialDeformation (X : ℝ × E → E) (t : ℝ) (a : E) :
    E →L[ℝ] E :=
  (fderiv ℝ X (t, a)).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- Spatial gradient of the same flow used in the velocity equation. -/
theorem material_deformation_hasFDerivAt
    (X : ℝ × E → E) (hX : ContDiff ℝ 2 X) (t : ℝ) (a : E) :
    HasFDerivAt (fun b => X (t, b)) (materialDeformation X t a) a := by
  sorry

/-- Differentiate the material flow equation in a reference direction. -/
theorem material_deformation_hasDerivAt
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 2 X) (hv : ∀ t, Differentiable ℝ (v t))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a e : E) :
    HasDerivAt (fun u => materialDeformation X u a e)
      (fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a e)) t := by
  sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E]

/-- Divergence of the velocity, computed in a fixed spatial basis. -/
noncomputable def materialFlowDivergence (b : Module.Basis ι ℝ E)
    (v : ℝ → E → E) (t : ℝ) (x : E) : ℝ :=
  (LinearMap.toMatrix b b (fderiv ℝ (v t) x).toLinearMap).trace

/-- Orientation enters change of variables, while Jacobi's evolution also holds
at a singular deformation. -/
theorem material_flow_jacobian_hasDerivAt
    (b : Module.Basis ι ℝ E) (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 2 X) (hv : ∀ t, Differentiable ℝ (v t))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a : E) :
    HasDerivAt (fun u => (materialDeformation X u a).det)
      ((materialDeformation X t a).det * materialFlowDivergence b v t (X (t, a))) t := by
  sorry

/-- Reynolds transport with the geometric identities derived from a single flow. -/
theorem reynolds_transport_of_smooth_flow
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (U : Set E) (hU : MeasurableSet U)
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 2 X) (hv : ∀ t, Differentiable ℝ (v t))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (q : ℝ × E → ℝ) (Dq : ℝ × E → (ℝ × E) →L[ℝ] ℝ)
    (hq : ∀ z, HasFDerivAt q (Dq z) z)
    (t₀ : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t₀)
    (hinj : ∀ t ∈ s, Set.InjOn (fun a => X (t, a)) U)
    (horient : ∀ t ∈ s, ∀ a ∈ U, 0 ≤ (materialDeformation X t a).det)
    (bound : E → ℝ)
    (hfmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
      (fun a => q (t, X (t, a)) * (materialDeformation X t a).det) (μ.restrict U))
    (hfint : IntegrableOn
      (fun a => q (t₀, X (t₀, a)) * (materialDeformation X t₀ a).det) U μ)
    (hrmeas : AEStronglyMeasurable (fun a =>
      reynoldsMaterialRate q Dq v (materialFlowDivergence b v) t₀ (X (t₀, a)) *
      (materialDeformation X t₀ a).det) (μ.restrict U))
    (hbound : ∀ᵐ a ∂μ.restrict U, ∀ t ∈ s,
      ‖reynoldsMaterialRate q Dq v (materialFlowDivergence b v) t (X (t, a)) *
      (materialDeformation X t a).det‖ ≤ bound a)
    (hbint : IntegrableOn bound U μ) :
    HasDerivAt (fun t => ∫ x in (fun a => X (t, a)) '' U, q (t, x) ∂μ)
      (∫ x in (fun a => X (t₀, a)) '' U,
        reynoldsMaterialRate q Dq v (materialFlowDivergence b v) t₀ x ∂μ) t₀ := by
  sorry

end Coelestis.ContinuumMechanics
