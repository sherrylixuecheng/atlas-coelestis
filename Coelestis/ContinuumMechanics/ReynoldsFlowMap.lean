import Coelestis.ContinuumMechanics.MaterialJacobian
import Coelestis.ContinuumMechanics.MaterialVolumeChangeVariables
import Coelestis.ContinuumMechanics.ReynoldsMaterialTransport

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
  exact ((hX.differentiable (by norm_num)) (t, a)).hasFDerivAt.comp a
    (hasFDerivAt_prodMk_right t a)

/-- Differentiate the material flow equation in a reference direction. -/
theorem material_deformation_hasDerivAt
    (X : ℝ × E → E) (v : ℝ → E → E)
    (hX : ContDiff ℝ 2 X) (hv : ∀ t, Differentiable ℝ (v t))
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = v t (X (t, a)))
    (t : ℝ) (a e : E) :
    HasDerivAt (fun u => materialDeformation X u a e)
      (fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a e)) t := by
  let d₂ := fderiv ℝ (fderiv ℝ X) (t, a)
  have hd₂ : HasFDerivAt (fderiv ℝ X) d₂ (t, a) := by
    exact ((hX.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hs := (hX.contDiffAt (x := (t, a))).isSymmSndFDerivAt (by
    simp)
  have hsp := ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp
    (t, a) hd₂).comp a (hasFDerivAt_prodMk_right t a)
  have hfield := ((hv t (X (t, a))).hasFDerivAt).comp a
    (material_deformation_hasFDerivAt X hX t a)
  have heq : (fun b : E => fderiv ℝ X (t, b) (1, 0)) =
      (fun b : E => v t (X (t, b))) := funext (hflow t)
  have hmixed : d₂ (0, e) (1, 0) =
      fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a e) := by
    change HasFDerivAt (fun b : E => fderiv ℝ X (t, b) (1, 0)) _ a at hsp
    rw [heq] at hsp
    exact congrArg (fun f : E →L[ℝ] E => f e) (hsp.fderiv.symm.trans hfield.fderiv)
  have htime := (((ContinuousLinearMap.apply ℝ E ((0 : ℝ), e)).hasFDerivAt.comp
    (t, a) hd₂).comp t (hasFDerivAt_prodMk_left t a)).hasDerivAt
  exact htime.congr_deriv ((hs (1, 0) (0, e)).trans hmixed)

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
  let F := fun u => LinearMap.toMatrix b b (materialDeformation X u a).toLinearMap
  let L := LinearMap.toMatrix b b (fderiv ℝ (v t) (X (t, a))).toLinearMap
  have hF (i j : ι) : HasDerivAt (fun u => F u i j) ((L * F t) i j) t := by
    let coord := ((Finsupp.lapply i).comp b.repr.toLinearMap).toContinuousLinearMap
    have h := coord.hasFDerivAt.comp_hasDerivAt t
      (material_deformation_hasDerivAt X v hX hv hflow t a (b j))
    have hFun : (fun u => F u i j) =
        (fun u => coord (materialDeformation X u a (b j))) := by
      funext u
      simp only [F, LinearMap.toMatrix_apply, coord, LinearMap.coe_toContinuousLinearMap',
        LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe]
    have hValue : (L * F t) i j =
        coord (fderiv ℝ (v t) (X (t, a)) (materialDeformation X t a (b j))) := by
      simp only [L, F, ← LinearMap.toMatrix_comp, LinearMap.toMatrix_apply, coord,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, Finsupp.lapply_apply,
        LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
    rw [hFun, hValue]
    exact h
  have h := material_jacobian_hasDerivAt F L t hF
  simpa only [F, LinearMap.det_toMatrix, L, materialFlowDivergence, mul_comm] using h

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
  have hchange (t : ℝ) (ht : t ∈ s) (g : E → ℝ) :=
    material_volume_change_variables μ U hU (fun a => X (t, a))
      (materialDeformation X t)
      (fun a _ => (material_deformation_hasFDerivAt X hX t a).hasFDerivWithinAt)
      (hinj t ht) (horient t ht) g
  apply reynolds_material_transport (μ.restrict U)
    (fun t => μ.restrict ((fun a => X (t, a)) '' U))
    (fun t a => X (t, a)) (fun t a => (materialDeformation X t a).det)
    q Dq v (materialFlowDivergence b v) bound t₀ s hs
  · filter_upwards [hs] with t ht
    exact hchange t ht (fun x => q (t, x))
  · exact hchange t₀ (mem_of_mem_nhds hs) _
  · exact Eventually.of_forall fun a t _ => by
      have h := (((hX.differentiable (by norm_num)) (t, a)).hasFDerivAt.comp t
        (hasFDerivAt_prodMk_left t a)).hasDerivAt
      exact h.congr_deriv (hflow t a)
  · exact Eventually.of_forall fun a t _ => hq (t, X (t, a))
  · exact Eventually.of_forall fun a t _ => material_flow_jacobian_hasDerivAt b X v hX hv hflow t a
  · exact hfmeas
  · exact hfint
  · exact hrmeas
  · exact hbound
  · exact hbint

end Coelestis.ContinuumMechanics
