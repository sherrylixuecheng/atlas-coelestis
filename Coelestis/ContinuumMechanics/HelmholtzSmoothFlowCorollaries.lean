import Coelestis.ContinuumMechanics.HelmholtzFlowRegularity
import Coelestis.ContinuumMechanics.HelmholtzKelvinStokes

/-!
# FL-07 · Helmholtz theorems and Reynolds transport with the C² flow map derived

**Theory.** The flux theorems of `HelmholtzEulerVorticity`, `HelmholtzLagrangianFlux` and
`HelmholtzKelvinStokes`, and Reynolds' transport theorem `reynolds_transport_of_smooth_flow`
(FL-25), take a jointly C² flow map `X` with `∂ₜX = u(t, X)` as a hypothesis (and Reynolds also
injectivity and orientation of `X(t, ·)`). `HelmholtzFlowRegularity` derives such a flow map from
the velocity. This module restates those theorems with every flow-map hypothesis discharged.
The existing statements are unchanged.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C² with spatial gradient
bounded by `K` (`hK`). The Helmholtz corollaries also assume the Euler equations with a gradient
acceleration (`hEuler`, potential `Q`), or the barotropic form of `HelmholtzEulerVorticity`. Each
corollary asserts the existence of the flow map (`X(0, a) = a`, `∂ₜX = u(t, X)`, which determine
it uniquely) together with the conclusion of the original theorem for every surface, chart or
region.

**Derived here.** One corollary per theorem, by applying `lagrangian_flow_smooth`:
`helmholtz_vorticity_flux_chart_independent_of_lipschitz_velocity`,
`helmholtz_disk_flux_of_lipschitz_velocity` (Kelvin + Stokes),
`helmholtz_barotropic_vorticity_flux_of_lipschitz_velocity`,
`helmholtz_vortex_lines_move_with_fluid_of_lipschitz_velocity`,
`helmholtz_incompressible_vortex_lines_of_lipschitz_velocity` and
`reynolds_transport_of_lipschitz_velocity`.

`reynolds_transport_of_lipschitz_velocity` (FL-07.24) uses no Euler or vorticity hypothesis: it is
Reynolds' transport theorem for the derived flow, kept in this module only because it shares the
flow-map step. It is to be filed under FL-25 (Reynolds transport), not under FL-07.

**Not covered.** Existence or regularity of Euler solutions; velocity fields without a global
gradient bound; the measurability and integrability hypotheses of Reynolds' theorem, which stay
as hypotheses.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory Coelestis.Plasma Real
open scoped NNReal Topology

local notation "R3" => (Fin 3 → ℝ)

/-- **Chart-independent Helmholtz II with the flow map derived.** -/
theorem helmholtz_vorticity_flux_chart_independent_of_lipschitz_velocity
    (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (S : ℝ × ℝ → R3), Differentiable ℝ S →
      ∀ (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ)),
        MeasurableSet A → (∀ y ∈ A, HasFDerivAt φ (φ' y) y) → InjOn φ A →
        (∀ y ∈ A, 0 < (φ' y).det) → ∀ s t : ℝ,
        (∫ y in A, (materialFluxFrame (eulerVorticity U (t, X (t, S (φ y))))
          (fderiv ℝ (fun w => X (t, S (φ w))) y (1, 0))
          (fderiv ℝ (fun w => X (t, S (φ w))) y (0, 1))).det) =
        ∫ z in φ '' A, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
          (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det := by
  obtain ⟨X, hzero, hpath, hX, hflow, -, -⟩ := lagrangian_flow_smooth U hU K hK
  exact ⟨X, hzero, hpath, fun S hS φ φ' A hA hφ hinj hpos s t =>
    helmholtz_vorticity_flux_chart_independent U Q hU hQ hEuler X hX hflow S hS φ φ' A hA hφ
      hinj hpos s t⟩

/-- **Helmholtz II by Kelvin + Stokes with the flow map derived**, for disk patches. -/
theorem helmholtz_disk_flux_of_lipschitz_velocity
    (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : Differentiable ℝ Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (P : ℝ × ℝ → R3), ContDiff ℝ 2 P → ∀ s t : ℝ,
        (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
          (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
            (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
            (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
        ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
          (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
            (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
            (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det := by
  obtain ⟨X, hzero, hpath, hX, hflow, -, -⟩ := lagrangian_flow_smooth U hU K hK
  exact ⟨X, hzero, hpath, fun P hP s t =>
    helmholtz_disk_flux_of_euler U Q (hU.of_le (by norm_num)) hQ hEuler X hX hflow P hP s t⟩

/-- **Barotropic Helmholtz II with the flow map derived.** -/
theorem helmholtz_barotropic_vorticity_flux_of_lipschitz_velocity
    (U : ℝ × R3 → R3) (ρ p h Φ : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hh : ContDiff ℝ 2 h) (hΦ : ContDiff ℝ 2 Φ)
    (hρ : ∀ q, 0 < ρ q)
    (hMomentum : ∀ q i, ρ q * (fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i) =
      -fderiv ℝ p q (0, Pi.single i 1) - ρ q * fderiv ℝ Φ q (0, Pi.single i 1))
    (hBarotropic : ∀ q i,
      fderiv ℝ p q (0, Pi.single i 1) = ρ q * fderiv ℝ h q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (S : ℝ × ℝ → R3), Differentiable ℝ S → ∀ (m : Measure (ℝ × ℝ)) (s t : ℝ),
        (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
          (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
        ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
          (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  obtain ⟨X, hzero, hpath, hX, hflow, -, -⟩ := lagrangian_flow_smooth U hU K hK
  exact ⟨X, hzero, hpath, fun S hS m s t =>
    helmholtz_barotropic_vorticity_flux U ρ p h Φ hU hh hΦ hρ hMomentum hBarotropic X hX hflow
      S hS m s t⟩

/-- **Cauchy's formula and vortex-line transport (compressible) with the C² flow map derived**,
in the `materialDeformation` form of `HelmholtzEulerVorticity`. -/
theorem helmholtz_vortex_lines_move_with_fluid_of_lipschitz_velocity
    (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) → ∀ s,
        (materialDeformation X t a).det • eulerVorticity U (t, X (t, a)) =
            materialDeformation X t a (eulerVorticity U (0, a)) ∧
          HasDerivAt (fun y => X (t, γ y))
            ((σ s * (materialDeformation X t (γ s)).det) •
              eulerVorticity U (t, X (t, γ s))) s := by
  obtain ⟨X, hzero, hpath, hX, hflow, -, -⟩ := lagrangian_flow_smooth U hU K hK
  exact ⟨X, hzero, hpath, fun t a γ σ hγ s =>
    helmholtz_vortex_lines_move_with_fluid U Q hU hQ hEuler X hX hzero hflow t a γ σ hγ s⟩

/-- **Incompressible Cauchy formula and vortex-line transport with the C² flow map derived.** -/
theorem helmholtz_incompressible_vortex_lines_of_lipschitz_velocity
    (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x,
      (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) → ∀ s,
        materialDeformation X t a (eulerVorticity U (0, a)) = eulerVorticity U (t, X (t, a)) ∧
          HasDerivAt (fun y => X (t, γ y)) (σ s • eulerVorticity U (t, X (t, γ s))) s := by
  obtain ⟨X, hzero, hpath, hX, hflow, -, -⟩ := lagrangian_flow_smooth U hU K hK
  exact ⟨X, hzero, hpath, fun t a γ σ hγ s =>
    helmholtz_incompressible_vortex_lines U Q hU hQ hEuler hIncompressible X hX hzero hflow
      t a γ σ hγ s⟩

/-- **Reynolds' transport theorem with the flow map derived** (FL-25's
`reynolds_transport_of_smooth_flow` with its hypotheses on the flow map, namely joint C²
regularity, the flow equation, injectivity and orientation, all discharged). The measurability
and domination hypotheses on the transported quantity remain. No Euler or vorticity hypothesis
is used; this result belongs to FL-25, not FL-07. -/
theorem reynolds_transport_of_lipschitz_velocity (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      ∀ (μ : Measure R3) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 3) ℝ R3)
        (Ω : Set R3), MeasurableSet Ω →
      ∀ (q : ℝ × R3 → ℝ) (Dq : ℝ × R3 → (ℝ × R3) →L[ℝ] ℝ), (∀ z, HasFDerivAt q (Dq z) z) →
      ∀ (t₀ : ℝ) (s : Set ℝ), s ∈ 𝓝 t₀ → ∀ (bound : R3 → ℝ),
        (∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable
          (fun a => q (t, X (t, a)) * (materialDeformation X t a).det) (μ.restrict Ω)) →
        IntegrableOn (fun a => q (t₀, X (t₀, a)) * (materialDeformation X t₀ a).det) Ω μ →
        AEStronglyMeasurable (fun a =>
          reynoldsMaterialRate q Dq (fun t x => U (t, x))
            (materialFlowDivergence b (fun t x => U (t, x))) t₀ (X (t₀, a)) *
          (materialDeformation X t₀ a).det) (μ.restrict Ω) →
        (∀ᵐ a ∂μ.restrict Ω, ∀ t ∈ s,
          ‖reynoldsMaterialRate q Dq (fun t x => U (t, x))
            (materialFlowDivergence b (fun t x => U (t, x))) t (X (t, a)) *
          (materialDeformation X t a).det‖ ≤ bound a) →
        IntegrableOn bound Ω μ →
        HasDerivAt (fun t => ∫ x in (fun a => X (t, a)) '' Ω, q (t, x) ∂μ)
          (∫ x in (fun a => X (t₀, a)) '' Ω,
            reynoldsMaterialRate q Dq (fun t x => U (t, x))
              (materialFlowDivergence b (fun t x => U (t, x))) t₀ x ∂μ) t₀ := by
  obtain ⟨X, hzero, hpath, hX, hflow, hinj, hdet⟩ := lagrangian_flow_smooth U hU K hK
  refine ⟨X, hzero, hpath, fun μ _ b Ω hΩ q Dq hq t₀ s hs bound hfmeas hfint hrmeas hbound
    hbint => ?_⟩
  have hv : ∀ t, Differentiable ℝ (fun x => U (t, x)) := fun t =>
    (hU.differentiable (by norm_num)).comp ((differentiable_const t).prodMk differentiable_id)
  exact reynolds_transport_of_smooth_flow μ b Ω hΩ X (fun t x => U (t, x)) hX hv hflow q Dq hq
    t₀ s hs (fun t _ => (hinj t).injOn) (fun t _ a _ => (hdet t a).le) bound hfmeas hfint
    hrmeas hbound hbint

end Coelestis.ContinuumMechanics
