import CoelestisStatements.ContinuumMechanics.ReynoldsFlowMap
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# FL-25 · Reynolds transport for a C¹ material flow

A time integral of the velocity equation can be differentiated in the
material labels on every compact time interval. The resulting integral
equation gives the time derivative of the deformation without mixed second
derivatives of the flow. The Jacobian and moving-domain integral then
satisfy the Reynolds identity. The flow is supplied, with local injectivity,
orientation preservation and an integrable bound for differentiation
under the spatial integral.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem material_deformation_c1_spatial
    (X : ℝ × E → E) (hX : ContDiff ℝ 1 X) (t : ℝ) (a : E) :
    HasFDerivAt (fun b => X (t, b)) (materialDeformation X t a) a := by
  sorry

variable [FiniteDimensional ℝ E]

/-- Spatial derivatives of a C¹ flow obey the variational equation. -/
theorem material_deformation_c1_hasDerivAt
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 1 X) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a e : E) :
    HasDerivAt (fun u => materialDeformation X u a e)
      (fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a e)) t := by
  sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orientation enters change of variables, while Jacobi's evolution also holds
at a singular deformation. -/
theorem material_flow_c1_jacobian_hasDerivAt
    (b : Module.Basis ι ℝ E) (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 1 X) (hv : ContDiff ℝ 1 (Function.uncurry v))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a : E) :
    HasDerivAt (fun u => (materialDeformation X u a).det)
      ((materialDeformation X t a).det * materialFlowDivergence b v t (X (t, a))) t := by
  sorry

/-- Reynolds transport with the geometric identities derived from a single flow. -/
theorem reynolds_transport_of_c1_flow
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (U : Set E) (hU : MeasurableSet U)
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 1 X) (hv : ContDiff ℝ 1 (Function.uncurry v))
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
