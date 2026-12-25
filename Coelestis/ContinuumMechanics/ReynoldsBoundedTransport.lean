import Coelestis.ContinuumMechanics.HelmholtzSmoothFlowCorollaries

/-!
# FL-41 · Reynolds transport over a bounded material region with every hypothesis discharged

**Theory.** Reynolds' transport theorem: for a region `Ω(t) = X(t, Ω)` carried by the flow of a
velocity field `u`, `d/dt ∫_{Ω(t)} q dx = ∫_{Ω(t)} (∂ₜq + u·∇q + q ∇·u) dx`.

`reynolds_material_transport` (formerly FL-41.1, re-exposed here as the wrapper
`rbt_reynolds_material_transport`, FL-41.4) takes the material change of variables (`hpull`,
`hpush`), the Jacobian evolution law `J̇ = J ∇·u` (`hJ`) and dominated-differentiation bounds as
hypotheses. `reynolds_transport_of_smooth_flow` (FL-52.3) already derives the change of variables
and the Jacobian law from a jointly C² flow map; `reynolds_transport_of_lipschitz_velocity`
(FL-07.24) also derives the flow map. Both keep the measurability and domination hypotheses.
This module removes those too, for a bounded region and a C¹ transported quantity.

**Setting and assumptions.**
* `reynolds_transport_bounded_of_smooth_flow`: finite-dimensional real space `E` with an additive
  Haar measure; a jointly C² flow map `X` with `∂ₜX = U(t, X)` for a C¹ velocity `U`;
  `X(t, ·)` injective and orientation-preserving on a bounded measurable region `Ω`; `q` of
  class C¹ in `(t, x)`. The rate is `∂ₜq + Dq·u + q ∇·u` (`reynoldsMaterialRate` with
  `Dq = fderiv q`), the divergence being the trace of the spatial Jacobian in any basis `b`.
* `reynolds_transport_bounded_of_lipschitz_velocity`: on `ℝ³`, a C² velocity whose spatial
  gradient is bounded by a global constant `K`; the flow map is derived
  (`lagrangian_flow_smooth`, FL-07.22) together with its injectivity and positive Jacobian.

**Proof sketch.** The integrand `(t, a) ↦ rate(t, X(t, a)) · det DₐX(t, a)` is continuous, hence
bounded on the compact set `[t₀ - 1, t₀ + 1] × closure Ω`; that constant is integrable over the
bounded region, and continuity gives the measurability conditions. The remaining work is
`reynolds_transport_of_smooth_flow`.

**Not covered.** Unbounded regions (they need decay of `q`), velocity fields without a global
gradient bound for the derived flow, non-smooth `q` or `u`.

Catalogue ids: FL-41.2, FL-41.3; wrapper FL-41.4 (formerly FL-41.1, GPT-6.2 Sol medium).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open MeasureTheory Filter
open scoped Topology NNReal

local notation "R3" => (Fin 3 → ℝ)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reynolds transport for a C¹ quantity over a bounded region carried by a given C² flow
map: change of variables, Jacobian evolution and domination are all derived. -/
theorem reynolds_transport_bounded_of_smooth_flow
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) (Ω : Set E) (hΩ : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω)
    (X : ℝ × E → E) (U : ℝ × E → E)
    (hX : ContDiff ℝ 2 X) (hU : ContDiff ℝ 1 U)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (hinj : ∀ t, Set.InjOn (fun a => X (t, a)) Ω)
    (horient : ∀ t, ∀ a ∈ Ω, 0 ≤ (materialDeformation X t a).det)
    (q : ℝ × E → ℝ) (hq : ContDiff ℝ 1 q) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ x in (fun a => X (t, a)) '' Ω, q (t, x) ∂μ)
      (∫ x in (fun a => X (t₀, a)) '' Ω,
        reynoldsMaterialRate q (fderiv ℝ q) (fun t x => U (t, x))
          (materialFlowDivergence b (fun t x => U (t, x))) t₀ x ∂μ) t₀ := by
  have hUd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hv : ∀ t, Differentiable ℝ (fun x => U (t, x)) := fun t =>
    hUd.comp ((differentiable_const t).prodMk differentiable_id)
  have hvf : ∀ t x, fderiv ℝ (fun y => U (t, y)) x =
      (fderiv ℝ U (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := fun t x =>
    ((hUd (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  have htr : Continuous (fun L : E →L[ℝ] E =>
      (LinearMap.toMatrix b b L.toLinearMap).trace) := by
    let T : (E →L[ℝ] E) →ₗ[ℝ] ℝ := (Matrix.traceLinearMap ι ℝ ℝ).comp
      ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ))
    exact T.continuous_of_finiteDimensional
  have hdiv : Continuous (fun p : ℝ × E =>
      materialFlowDivergence b (fun t x => U (t, x)) p.1 p.2) := by
    have h : (fun p : ℝ × E => materialFlowDivergence b (fun t x => U (t, x)) p.1 p.2) =
        fun p => (LinearMap.toMatrix b b
          ((fderiv ℝ U p).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap).trace := by
      funext p
      simp only [materialFlowDivergence, hvf]
    rw [h]
    exact htr.comp ((hU.continuous_fderiv one_ne_zero).clm_comp continuous_const)
  have hrate : Continuous (fun p : ℝ × E =>
      reynoldsMaterialRate q (fderiv ℝ q) (fun t x => U (t, x))
        (materialFlowDivergence b (fun t x => U (t, x))) p.1 p.2) := by
    unfold reynoldsMaterialRate
    exact ((hq.continuous_fderiv one_ne_zero).clm_apply
      (continuous_const.prodMk hU.continuous)).add (hq.continuous.mul hdiv)
  have hdet : Continuous (fun p : ℝ × E => (materialDeformation X p.1 p.2).det) := by
    unfold materialDeformation
    exact ContinuousLinearMap.continuous_det.comp
      ((hX.continuous_fderiv (by norm_num)).clm_comp continuous_const)
  have hXc : Continuous fun p : ℝ × E => (p.1, X (p.1, p.2)) :=
    continuous_fst.prodMk hX.continuous
  have hG : Continuous fun p : ℝ × E =>
      reynoldsMaterialRate q (fderiv ℝ q) (fun t x => U (t, x))
        (materialFlowDivergence b (fun t x => U (t, x))) p.1 (X (p.1, p.2)) *
        (materialDeformation X p.1 p.2).det :=
    (hrate.comp hXc).mul hdet
  have hQ : Continuous fun p : ℝ × E => q (p.1, X (p.1, p.2)) *
      (materialDeformation X p.1 p.2).det :=
    (hq.continuous.comp hXc).mul hdet
  have hcl : IsCompact (closure Ω) := hΩb.isCompact_closure
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ 1).prod hcl).exists_bound_of_continuousOn
    hG.continuousOn
  refine reynolds_transport_of_smooth_flow μ b Ω hΩ X (fun t x => U (t, x)) hX hv hflow q
    (fderiv ℝ q) (fun z => ((hq.differentiable one_ne_zero) z).hasFDerivAt) t₀ (Metric.ball t₀ 1)
    (Metric.ball_mem_nhds t₀ one_pos) (fun t _ => hinj t) (fun t _ => horient t)
    (fun _ => C) ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (hQ.comp (Continuous.prodMk_right t)).aestronglyMeasurable
  · exact ((hQ.comp (Continuous.prodMk_right t₀)).continuousOn.integrableOn_compact hcl).mono_set
      subset_closure
  · exact (hG.comp (Continuous.prodMk_right t₀)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hΩ] with a ha t ht
    exact hC (t, a) ⟨Metric.ball_subset_closedBall ht, subset_closure ha⟩
  · exact integrableOn_const hΩb.measure_lt_top.ne

end General

/-- Reynolds transport for a C¹ quantity over a bounded region with the C² flow map of a C²
velocity with bounded gradient derived: no hypothesis on the flow map or the integrals. -/
theorem reynolds_transport_bounded_of_lipschitz_velocity (U : ℝ × R3 → R3)
    (hU : ContDiff ℝ 2 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (μ : Measure R3) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 3) ℝ R3)
        (Ω : Set R3), MeasurableSet Ω → Bornology.IsBounded Ω →
      ∀ (q : ℝ × R3 → ℝ), ContDiff ℝ 1 q → ∀ t₀ : ℝ,
        HasDerivAt (fun t => ∫ x in (fun a => X (t, a)) '' Ω, q (t, x) ∂μ)
          (∫ x in (fun a => X (t₀, a)) '' Ω,
            reynoldsMaterialRate q (fderiv ℝ q) (fun t x => U (t, x))
              (materialFlowDivergence b (fun t x => U (t, x))) t₀ x ∂μ) t₀ := by
  obtain ⟨X, hzero, hpath, hX, hflow, hinj, hdet⟩ := lagrangian_flow_smooth U hU K hK
  refine ⟨X, hzero, hpath, fun μ _ b Ω hΩ hΩb q hq t₀ => ?_⟩
  exact reynolds_transport_bounded_of_smooth_flow μ b Ω hΩ hΩb X U hX
    (hU.of_le (by norm_num)) hflow (fun t => (hinj t).injOn) (fun t a _ => (hdet t a).le) q hq t₀

/-! ## FL-41 hypothesis version re-exposed

Wrapper, with the hypotheses of the original intact, of the hypothesis-supplied Reynolds
transport theorem from `ContinuumMechanics.ReynoldsMaterialTransport` (written by GPT-6.2 Sol
medium), so that every FL-41 proposition lives in this module. -/

/-- FL-41.4 (formerly FL-41.1). Reynolds transport given the material change of variables,
the Jacobian evolution law and local domination as hypotheses.
Wrapper of `reynolds_material_transport` (`ReynoldsMaterialTransport`). -/
theorem rbt_reynolds_material_transport {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure A) (ω : ℝ → Measure E)
    (X : ℝ → A → E) (J : ℝ → A → ℝ)
    (q : ℝ × E → ℝ) (Dq : ℝ × E → (ℝ × E) →L[ℝ] ℝ)
    (v : ℝ → E → E) (divV : ℝ → E → ℝ) (bound : A → ℝ)
    (t₀ : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t₀)
    (hpull : ∀ᶠ t in 𝓝 t₀,
      (∫ x, q (t, x) ∂(ω t)) = ∫ a, q (t, X t a) * J t a ∂μ)
    (hpush : (∫ x, reynoldsMaterialRate q Dq v divV t₀ x ∂(ω t₀)) =
      ∫ a, reynoldsMaterialRate q Dq v divV t₀ (X t₀ a) * J t₀ a ∂μ)
    (hX : ∀ᵐ a ∂μ, ∀ t ∈ s, HasDerivAt (fun u => X u a) (v t (X t a)) t)
    (hq : ∀ᵐ a ∂μ, ∀ t ∈ s, HasFDerivAt q (Dq (t, X t a)) (t, X t a))
    (hJ : ∀ᵐ a ∂μ, ∀ t ∈ s,
      HasDerivAt (fun u => J u a) (J t a * divV t (X t a)) t)
    (hfmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun a => q (t, X t a) * J t a) μ)
    (hfint : Integrable (fun a => q (t₀, X t₀ a) * J t₀ a) μ)
    (hrmeas : AEStronglyMeasurable
      (fun a => reynoldsMaterialRate q Dq v divV t₀ (X t₀ a) * J t₀ a) μ)
    (hbound : ∀ᵐ a ∂μ, ∀ t ∈ s, ‖reynoldsMaterialRate q Dq v divV t (X t a) * J t a‖ ≤ bound a)
    (hbint : Integrable bound μ) :
    HasDerivAt (fun t => ∫ x, q (t, x) ∂(ω t))
      (∫ x, reynoldsMaterialRate q Dq v divV t₀ x ∂(ω t₀)) t₀ :=
  reynolds_material_transport μ ω X J q Dq v divV bound t₀ s hs hpull hpush hX hq hJ hfmeas hfint
    hrmeas hbound hbint

end Coelestis.ContinuumMechanics
