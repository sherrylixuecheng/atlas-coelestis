import CoelestisStatements.ContinuumMechanics.HelmholtzLagrangianFlow

/-!
# FL-07 · Helmholtz's second theorem with the Lagrangian flow derived

**Theory.** Helmholtz's second vortex theorem: the vorticity flux through a surface moving with
the fluid is constant in time. `HelmholtzEulerVorticity` proves it for a given jointly C² flow
map. This module removes that hypothesis. The flow map and its spatial derivative are the ones
derived in `HelmholtzLagrangianFlow` from the velocity field, which only gives differentiability
of each `X(t, ·)` and the Jacobian (variational) equation, not joint C² regularity.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C² on all of space-time,
satisfying the Euler equations with a gradient acceleration `uₜ + (u·∇)u = −∇Q`, `Q` of class
C² (`hEuler`), with spatial velocity gradient bounded by `K` (`hK`, so that particle paths
exist for all times). Surfaces are differentiable label parametrizations `S : ℝ² → ℝ³`; the flux
is the signed parameter integral of `det[ω, ∂ᵤ(X ∘ S), ∂ᵥ(X ∘ S)]` against an arbitrary measure,
as in PL-06 and `HelmholtzEulerVorticity`.

**Derived here.**
* `flow_jacobian_pos` (Liouville): for any flow map whose spatial derivative solves the
  Jacobian equation with `F(0) = id`, `det F(t, a) > 0` for all times. Jacobi's formula
  `J' = (∇·u) J` and linear-ODE uniqueness show `J` never vanishes; `J(0) = 1` and the
  intermediate value theorem give positivity.
* `lagrangian_flux_density_eq_initial`: pointwise, the flux density at time `t` through the
  transported patch equals the flux density of the initial vorticity through `S`. Inputs:
  Cauchy's formula `det F · ω(t, X) = F ω₀` (`HelmholtzLagrangianFlow`), `det F ≠ 0`, and the
  PL-06 pullback identity `material_patch_flux_pullback`.
* `helmholtz_vorticity_flux_of_lipschitz_velocity` (headline): the flow map exists, is
  orientation preserving, and the vorticity flux through every transported differentiable patch
  is the same at all times. No flow-map hypothesis is assumed.
* `material_flux_chart_change`, `helmholtz_vorticity_flux_chart_independent`: the signed flux is
  unchanged under an injective orientation-preserving C¹ change of labels on a measurable set
  (Lebesgue measure), by the change-of-variables formula; so the flux depends on the patch and
  its orientation, not on the parametrization.

**Not covered.** Existence or regularity of Euler solutions; velocity fields without a global
gradient bound; fluxes through embedded surfaces with surface measure (only parametrized
patches, now chart-independent under orientation-preserving reparametrization); the Kelvin +
Stokes route.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory Coelestis.Plasma
open scoped NNReal Topology Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- **Liouville: the derived flow is orientation preserving.** For a C¹ velocity field and any
flow map whose spatial derivative `F` solves the Jacobian equation `∂ₜF = (∇u)(t, X) F` with
`F(0) = id`, the Jacobian `det F(t, a)` is positive at every time. -/
theorem flow_jacobian_pos (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (t : ℝ) (a : R3) :
    0 < (F t a).det := by
  sorry

/-- **Pointwise flux identity for the derived flow.** For Euler flow with a gradient acceleration
and any flow map whose spatial derivative `F` solves the Jacobian equation, the flux density of
the vorticity through the transported patch `X(t, S(·))` at time `t` equals the flux density of
the initial vorticity through `S`. -/
theorem lagrangian_flux_density_eq_initial (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hzero : ∀ a, X (0, a) = a)
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFX : ∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (t : ℝ) (z : ℝ × ℝ) :
    (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det =
    (materialFluxFrame (eulerVorticity U (0, S z))
      (fderiv ℝ S z (1, 0)) (fderiv ℝ S z (0, 1))).det := by
  sorry

/-- **Helmholtz's second theorem with the Lagrangian flow derived.** For a C² Euler flow with a
gradient acceleration whose spatial velocity gradient is bounded, the flow map `X` and its
spatial derivative `F` exist, `det F > 0`, and the vorticity flux through every transported
differentiable patch `X(t, S(·))` is the same at all times. No flow-map hypothesis is assumed. -/
theorem helmholtz_vorticity_flux_of_lipschitz_velocity (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a, 0 < (F t a).det) ∧
      ∀ (S : ℝ × ℝ → R3), Differentiable ℝ S → ∀ (m : Measure (ℝ × ℝ)) (s t : ℝ),
        (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
          (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
        ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
          (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
          (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  sorry

/-- Changing the tangent pair to `(p u + q v, r u + s v)` multiplies the signed flux density
`det[b, u, v]` by the Jacobian `p s − q r`. -/
theorem materialFluxFrame_det_lincomb (b u v : R3) (p q r s : ℝ) :
    (materialFluxFrame b (p • u + q • v) (r • u + s • v)).det =
      (p * s - q * r) * (materialFluxFrame b u v).det := by
  sorry

/-- **Chart independence of the signed flux.** For an injective orientation-preserving C¹ change
of labels `φ` on a measurable set `A` of the label plane (Lebesgue measure), the signed flux of
`B` through the patch `P(φ(A))` is the same whether it is computed in the chart `P` over `φ(A)`
or in the chart `P ∘ φ` over `A`. -/
theorem material_flux_chart_change (B : R3 → R3) (P : ℝ × ℝ → R3) (hP : Differentiable ℝ P)
    (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hφ : ∀ y ∈ A, HasFDerivAt φ (φ' y) y) (hinj : InjOn φ A)
    (hpos : ∀ y ∈ A, 0 < (φ' y).det) :
    (∫ z in φ '' A, (materialFluxFrame (B (P z)) (fderiv ℝ P z (1, 0))
      (fderiv ℝ P z (0, 1))).det) =
    ∫ y in A, (materialFluxFrame (B (P (φ y))) (fderiv ℝ (fun w => P (φ w)) y (1, 0))
      (fderiv ℝ (fun w => P (φ w)) y (0, 1))).det := by
  sorry

/-- **Helmholtz's second theorem, chart-independent form.** For Euler flow with a gradient
acceleration and a C² flow map, the vorticity flux through the transported patch
`X(t, S(φ(A)))`, computed in the chart `S ∘ φ` over `A` at time `t`, equals the flux computed in
the chart `S` over `φ(A)` at any other time `s`; `φ` is an injective orientation-preserving C¹
change of labels on a measurable set `A` (Lebesgue measure). -/
theorem helmholtz_vorticity_flux_chart_independent (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
    (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ))
    (hA : MeasurableSet A) (hφ : ∀ y ∈ A, HasFDerivAt φ (φ' y) y) (hinj : InjOn φ A)
    (hpos : ∀ y ∈ A, 0 < (φ' y).det) (s t : ℝ) :
    (∫ y in A, (materialFluxFrame (eulerVorticity U (t, X (t, S (φ y))))
      (fderiv ℝ (fun w => X (t, S (φ w))) y (1, 0))
      (fderiv ℝ (fun w => X (t, S (φ w))) y (0, 1))).det) =
    ∫ z in φ '' A, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det := by
  sorry

end Coelestis.ContinuumMechanics
