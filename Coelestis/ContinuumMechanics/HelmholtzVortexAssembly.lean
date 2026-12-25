import Coelestis.ContinuumMechanics.HelmholtzEulerVorticity
import Coelestis.ContinuumMechanics.HelmholtzLagrangianFlow
import Coelestis.ContinuumMechanics.HelmholtzLagrangianFlux
import Coelestis.ContinuumMechanics.HelmholtzKelvinStokes
import Coelestis.ContinuumMechanics.HelmholtzFlowRegularity
import Coelestis.ContinuumMechanics.HelmholtzSmoothFlowCorollaries

/-!
# FL-07 · Helmholtz vortex theorems: assembly

**Theory.** Helmholtz (1858): in an ideal barotropic fluid with a conservative body force,
(I) vortex lines move with the fluid, (II) the vorticity flux through a material surface is
constant in time, and (III) the strength of a vortex tube is the same at every cross-section.

This module re-exposes, under one module, the results proved in `HelmholtzEulerVorticity`,
`HelmholtzLagrangianFlow`, `HelmholtzLagrangianFlux`, `HelmholtzKelvinStokes`,
`HelmholtzFlowRegularity` and `HelmholtzSmoothFlowCorollaries`. Each theorem below is either a
wrapper of one theorem with its hypotheses intact, or (FL-07.16, .17, .18, .20, .22, .23) the
conjunction of the listed theorems, each conjunct carrying its own hypotheses unchanged. Nothing
new is derived here.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C² (C¹ where stated) on all of
space-time; Euler's equations with a gradient acceleration `∂ₜu + (u·∇)u = −∇Q`, or the barotropic
form `ρ(∂ₜu + (u·∇)u) = −∇p − ρ∇Φ` with `∇p = ρ∇h`; material statements use a flow map `X` with
`∂ₜX = U(t, X)`, either given (C²) or derived from a velocity with a global-in-time spatial-gradient
bound `K`. Fluxes are parameter integrals over differentiable label parametrizations; the
Kelvin + Stokes route covers disk patches; tubes are C²-parametrized over a square (FL-62).

**Version.** Smooth classical solutions with a global spatial-gradient bound for the derived-flow
forms. FL-07.24 (Reynolds transport with the flow map derived) uses no Euler or vorticity
hypothesis; FL-25 crosslists it.

**Not covered.** Existence and regularity of Euler solutions; velocity fields without a global
gradient bound; surface-measure integrals and glued charts; non-disk patches for the Kelvin +
Stokes route; viscous, baroclinic and weak-solution versions.

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set Filter MeasureTheory Coelestis.Plasma Real
open scoped NNReal Topology Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- FL-07.1. Jet form of the vorticity equation: if the space-differentiated Euler equation holds for
symmetric second derivatives `H` of velocity and `P` of the acceleration potential, then the
vorticity jet is trace-free and the curl of `∂ₜ∇u` equals the curl of the jet of `u × ω`. -/
theorem euler_vorticity_jet_identity
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j)) :
    (jetVorticityGradient H).trace = 0 ∧
      cartesianCurl At =
        cartesianCurl (inductionCrossGradient u (cartesianCurl A) A (jetVorticityGradient H)) := 
  Coelestis.ContinuumMechanics.euler_jet_vorticity_induction u A At P H hH hP hEuler

/-- FL-07.2. Vorticity equation derived from the Euler equations with a gradient acceleration:
`∇·ω = 0` and `ωₜ = ∇ × (u × ω)` at every point. -/
theorem euler_vorticity_transport_equation (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    (patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x)).trace = 0 ∧
      fderiv ℝ (eulerVorticity U) (t, x) (1, 0) =
        cartesianCurl (patchDeformationMatrix
          (fderiv ℝ (fun y => U (t, y) ⨯₃ eulerVorticity U (t, y)) x)) := 
  Coelestis.ContinuumMechanics.euler_vorticity_equation U Q hU hQ hEuler t x

/-- FL-07.3. Vortex-stretching law in Eulerian form: `ωₜ + (u·∇)ω = (ω·∇)u − (∇·u)ω`. -/
theorem euler_vortex_stretching_law (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    fderiv ℝ (eulerVorticity U) (t, x) (1, 0) +
        patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x) *ᵥ U (t, x) =
      patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x) *ᵥ eulerVorticity U (t, x) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace •
          eulerVorticity U (t, x) := 
  Coelestis.ContinuumMechanics.euler_vorticity_stretching U Q hU hQ hEuler t x

/-- FL-07.4. Vortex-stretching law along trajectories of the flow map:
`d/dt ω(t, X(t, a)) = (∇u) ω − (∇·u) ω`. -/
theorem euler_vortex_stretching_along_trajectories (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) (τ : ℝ) (a : R3) :
    HasDerivAt (fun σ => eulerVorticity U (σ, X (σ, a)))
      (fderiv ℝ (fun y => U (τ, y)) (X (τ, a)) (eulerVorticity U (τ, X (τ, a))) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (τ, y)) (X (τ, a)))).trace •
          eulerVorticity U (τ, X (τ, a))) τ := 
  Coelestis.ContinuumMechanics.euler_vorticity_stretching_along_flow U Q hU hQ hEuler X hX hflow τ a

/-- FL-07.5. Helmholtz's second theorem for Euler flow with a gradient acceleration: the vorticity flux
through a material surface is the same at any two times. -/
theorem vorticity_flux_constant_gradient_euler (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := 
  Coelestis.ContinuumMechanics.helmholtz_vorticity_flux_conserved U Q hU hQ hEuler X hX hflow S hS m s t

/-- FL-07.6. Helmholtz's second theorem for barotropic Euler flow with a conservative body force: the
vorticity flux through a material surface is the same at any two times. -/
theorem helmholtz_second_theorem_barotropic (U : ℝ × R3 → R3) (ρ p h Φ : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hh : ContDiff ℝ 2 h) (hΦ : ContDiff ℝ 2 Φ)
    (hρ : ∀ q, 0 < ρ q)
    (hMomentum : ∀ q i, ρ q * (fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i) =
      -fderiv ℝ p q (0, Pi.single i 1) - ρ q * fderiv ℝ Φ q (0, Pi.single i 1))
    (hBarotropic : ∀ q i,
      fderiv ℝ p q (0, Pi.single i 1) = ρ q * fderiv ℝ h q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := 
  Coelestis.ContinuumMechanics.helmholtz_barotropic_vorticity_flux U ρ p h Φ hU hh hΦ hρ hMomentum hBarotropic X hX hflow S hS m s t

/-- FL-07.7. Helmholtz's first theorem for Euler flow with a gradient acceleration (compressible allowed):
`J ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial vorticity are carried to
curves tangent to the current vorticity. -/
theorem helmholtz_first_theorem_compressible (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    (materialDeformation X t a).det • eulerVorticity U (t, X (t, a)) =
        materialDeformation X t a (eulerVorticity U (0, a)) ∧
      HasDerivAt (fun y => X (t, γ y))
        ((σ s * (materialDeformation X t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := 
  Coelestis.ContinuumMechanics.helmholtz_vortex_lines_move_with_fluid U Q hU hQ hEuler X hX hzero hflow t a γ σ hγ s

/-- FL-07.8. Helmholtz's first theorem for incompressible Euler flow: Cauchy's vorticity formula
`F ω₀ = ω(t, X)` and transport of initial vortex lines to curves tangent to `ω(t, ·)`. -/
theorem helmholtz_first_theorem_incompressible (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    materialDeformation X t a (eulerVorticity U (0, a)) = eulerVorticity U (t, X (t, a)) ∧
      HasDerivAt (fun y => X (t, γ y)) (σ s • eulerVorticity U (t, X (t, γ s))) s := 
  Coelestis.ContinuumMechanics.helmholtz_incompressible_vortex_lines U Q hU hQ hEuler hIncompressible X hX hzero hflow t a γ σ hγ s

/-- FL-07.9. The curl of a C² velocity field is divergence-free. -/
theorem curl_velocity_divergence_free (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (t : ℝ) (x : R3) :
    vectorFieldDivergence (fun y => eulerVorticity U (t, y)) x = 0 := 
  Coelestis.ContinuumMechanics.euler_vorticity_divergence_free U hU t x

/-- FL-07.10. Helmholtz's third theorem for the vorticity of a C² velocity field: equal strength at both
ends of a C²-parametrized vortex tube whose lateral faces are vortex surfaces. -/
theorem helmholtz_third_theorem_euler_tube (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U) (t : ℝ)
    (Φ : R3 → R3) (s₀ s₁ : ℝ) (W : Set R3)
    (hle : s₀ ≤ s₁) (hWopen : IsOpen W) (hBox : vortexTubeBox s₀ s₁ ⊆ W)
    (hΦ : ContDiffOn ℝ 2 Φ W)
    (hSideU : ∀ p ∈ vortexTubeBox s₀ s₁, (p 1 = 0 ∨ p 1 = 1) →
      eulerVorticity U (t, Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 2 p) = 0)
    (hSideV : ∀ p ∈ vortexTubeBox s₀ s₁, (p 2 = 0 ∨ p 2 = 1) →
      eulerVorticity U (t, Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 1 p) = 0) :
    vortexTubeStrength (fun y => eulerVorticity U (t, y)) Φ s₀ =
      vortexTubeStrength (fun y => eulerVorticity U (t, y)) Φ s₁ := 
  Coelestis.ContinuumMechanics.helmholtz_euler_tube_strength U hU t Φ s₀ s₁ W hle hWopen hBox hΦ hSideU hSideV

/-- FL-07.11. **Global Picard–Lindelöf** for a time-dependent field on ℝ³ that is jointly continuous and
globally `K`-Lipschitz in space: there is an integral curve through `x₀` at time `0`, defined
for all times. -/
theorem global_integral_curve_lipschitz (v : ℝ → R3 → R3) (K : ℝ≥0)
    (hvc : Continuous (Function.uncurry v)) (hLip : ∀ t, LipschitzWith K (v t)) (x₀ : R3) :
    ∃ α : ℝ → R3, α 0 = x₀ ∧ ∀ t, HasDerivAt α (v t (α t)) t := 
  Coelestis.ContinuumMechanics.exists_global_integral_curve v K hvc hLip x₀

/-- FL-07.12. **Lagrangian flow map of a C¹ velocity field with bounded spatial gradient** (derived from
Picard–Lindelöf and Grönwall). There is a flow map `X` with `X(0, a) = a` and `∂ₜX = u(t, X)`
for all times; it is unique; each `X(t, ·)` is differentiable with derivative `F t a`; and `F`
solves the Jacobian (variational) equation `∂ₜF = (∇u)(t, X) F` with `F 0 a = id`. -/
theorem lagrangian_flow_exists_unique (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) ∧
      (∀ Y : ℝ × R3 → R3, (∀ a, Y (0, a) = a) →
        (∀ t a, HasDerivAt (fun s => Y (s, a)) (U (t, Y (t, a))) t) → Y = X) := 
  Coelestis.ContinuumMechanics.lagrangian_flow_of_lipschitz_velocity U hU K hK

/-- FL-07.13. **Cauchy's vorticity formula and Helmholtz's first theorem for a C¹ flow map.** For Euler flow
with a gradient acceleration and any flow map `X` whose spatial derivative `F` solves the
Jacobian equation, `det F · ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial
vorticity are carried to curves tangent to the current vorticity. Joint C² regularity of `X` is
not required. -/
theorem cauchy_vorticity_formula_C1_flow (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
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
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    (F t a).det • eulerVorticity U (t, X (t, a)) = F t a (eulerVorticity U (0, a)) ∧
      HasDerivAt (fun y => X (t, γ y))
        ((σ s * (F t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := 
  Coelestis.ContinuumMechanics.helmholtz_cauchy_vorticity_of_C1_flow U Q hU hQ hEuler X F hzero hpath hF0 hFX hFode t a γ σ hγ s

/-- FL-07.14. **Helmholtz's first theorem with the Lagrangian flow derived.** For a C² Euler flow with a
gradient acceleration whose spatial velocity gradient is bounded, the (unique) flow map and its
spatial derivative exist, and they satisfy Cauchy's formula `det F · ω(t, X) = F ω(0, a)` and the
transport of vortex lines. No flow-map hypothesis is assumed. -/
theorem helmholtz_first_theorem_derived_flow (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      (∀ t a, (F t a).det • eulerVorticity U (t, X (t, a)) = F t a (eulerVorticity U (0, a))) ∧
      ∀ (t : ℝ) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) →
        ∀ s, HasDerivAt (fun y => X (t, γ y))
          ((σ s * (F t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := 
  Coelestis.ContinuumMechanics.helmholtz_vortex_lines_of_lipschitz_velocity U Q hU hQ hEuler K hK

/-- FL-07.15. **Liouville: the derived flow is orientation preserving.** For a C¹ velocity field and any
flow map whose spatial derivative `F` solves the Jacobian equation `∂ₜF = (∇u)(t, X) F` with
`F(0) = id`, the Jacobian `det F(t, a)` is positive at every time. -/
theorem lagrangian_flow_jacobian_pos (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (F : ℝ → R3 → (R3 →L[ℝ] R3))
    (hpath : ∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t)
    (hF0 : ∀ a, F 0 a = ContinuousLinearMap.id ℝ R3)
    (hFode : ∀ t a e, HasDerivAt (fun s => F s a e)
      (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)
    (t : ℝ) (a : R3) :
    0 < (F t a).det := 
  Coelestis.ContinuumMechanics.flow_jacobian_pos U hU X F hpath hF0 hFode t a

/-- FL-07.16. **Helmholtz II with the flow map derived**: the pointwise identity of the material
flux density with its initial value, and the constancy of the vorticity flux through every
transported surface (`lagrangian_flux_density_eq_initial` ∧
`helmholtz_vorticity_flux_of_lipschitz_velocity`, hypotheses unchanged). -/
theorem helmholtz_second_theorem_derived_flow :
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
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
      (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S) (t : ℝ) (z : ℝ × ℝ),
        (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
        (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
        (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det =
        (materialFluxFrame (eulerVorticity U (0, S z))
        (fderiv ℝ S z (1, 0)) (fderiv ℝ S z (0, 1))).det) ∧
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
      (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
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
        (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m) := ⟨Coelestis.ContinuumMechanics.lagrangian_flux_density_eq_initial, Coelestis.ContinuumMechanics.helmholtz_vorticity_flux_of_lipschitz_velocity⟩

/-- FL-07.17. **Chart independence of the signed flux** under an orientation-preserving
injective relabelling, and the chart-independent form of Helmholtz II
(`material_flux_chart_change` ∧ `helmholtz_vorticity_flux_chart_independent`, hypotheses
unchanged). -/
theorem helmholtz_second_theorem_chart_independent :
    (∀ (B : R3 → R3) (P : ℝ × ℝ → R3) (hP : Differentiable ℝ P)
      (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ))
      (hA : MeasurableSet A) (hφ : ∀ y ∈ A, HasFDerivAt φ (φ' y) y) (hinj : InjOn φ A)
      (hpos : ∀ y ∈ A, 0 < (φ' y).det),
        (∫ z in φ '' A, (materialFluxFrame (B (P z)) (fderiv ℝ P z (1, 0))
        (fderiv ℝ P z (0, 1))).det) =
        ∫ y in A, (materialFluxFrame (B (P (φ y))) (fderiv ℝ (fun w => P (φ w)) y (1, 0))
        (fderiv ℝ (fun w => P (φ w)) y (0, 1))).det) ∧
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
      (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
      (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
      (S : ℝ × ℝ → R3) (hS : Differentiable ℝ S)
      (φ : ℝ × ℝ → ℝ × ℝ) (φ' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (A : Set (ℝ × ℝ))
      (hA : MeasurableSet A) (hφ : ∀ y ∈ A, HasFDerivAt φ (φ' y) y) (hinj : InjOn φ A)
      (hpos : ∀ y ∈ A, 0 < (φ' y).det) (s t : ℝ),
        (∫ y in A, (materialFluxFrame (eulerVorticity U (t, X (t, S (φ y))))
        (fderiv ℝ (fun w => X (t, S (φ w))) y (1, 0))
        (fderiv ℝ (fun w => X (t, S (φ w))) y (0, 1))).det) =
        ∫ z in φ '' A, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
        (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
        (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det) := ⟨Coelestis.ContinuumMechanics.material_flux_chart_change, Coelestis.ContinuumMechanics.helmholtz_vorticity_flux_chart_independent⟩

/-- FL-07.18. **Stokes' theorem on a rectangle and on a polar disk of labels**
(`stokes_rectangle` ∧ `stokes_disk`, hypotheses unchanged). -/
theorem stokes_theorem_rectangle_and_disk :
    (∀ (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
      (hS : ContDiff ℝ 2 S) (a₁ b₁ a₂ b₂ : ℝ),
        (∫ x in a₁..b₁, ∫ y in a₂..b₂,
        (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S (x, y)))))
        (fderiv ℝ S (x, y) (1, 0)) (fderiv ℝ S (x, y) (0, 1))).det) =
        (∫ x in a₁..b₁, u (S (x, a₂)) ⬝ᵥ fderiv ℝ S (x, a₂) (1, 0)) -
        (∫ x in a₁..b₁, u (S (x, b₂)) ⬝ᵥ fderiv ℝ S (x, b₂) (1, 0)) +
        (∫ y in a₂..b₂, u (S (b₁, y)) ⬝ᵥ fderiv ℝ S (b₁, y) (0, 1)) -
        ∫ y in a₂..b₂, u (S (a₁, y)) ⬝ᵥ fderiv ℝ S (a₁, y) (0, 1)) ∧
    (∀ (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
      (hS : ContDiff ℝ 2 S) (hper : ∀ r, S (r, 2 * π) = S (r, 0))
      (hcenter : ∀ θ, S (0, θ) = S (0, 0)),
        (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
        (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S (r, θ)))))
        (fderiv ℝ S (r, θ) (1, 0)) (fderiv ℝ S (r, θ) (0, 1))).det) =
        ∫ θ in (0 : ℝ)..(2 * π), u (S (1, θ)) ⬝ᵥ fderiv ℝ S (1, θ) (0, 1)) := ⟨Coelestis.ContinuumMechanics.stokes_rectangle, Coelestis.ContinuumMechanics.stokes_disk⟩

/-- FL-07.19. **Stokes step of the Kelvin route.** The vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, equals the circulation (in the sense of FL-08) of the
velocity around its material boundary loop `σ ↦ X(t, P(cos 2πσ, sin 2πσ))`. -/
theorem material_disk_flux_circulation (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
      ContinuumMechanics.Fluids.circulation (fun τ x => U (τ, x))
        (fun τ σ => X (τ, polarPatch P (1, 2 * π * σ))) t := 
  Coelestis.ContinuumMechanics.material_disk_flux_eq_circulation U hU X hX P hP t

/-- FL-07.20. **Helmholtz II by the Kelvin + Stokes route**: from Kelvin's circulation theorem
(FL-08) with a potential acceleration, and in the Euler form with a gradient acceleration
(`helmholtz_disk_flux_via_kelvin` ∧ `helmholtz_disk_flux_of_euler`, hypotheses unchanged). -/
theorem helmholtz_second_theorem_kelvin_stokes :
    (∀ (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
      (h : ℝ → R3 → ℝ) (hh : ∀ t, Differentiable ℝ (h t))
      (hacc : ∀ t x, ContinuumMechanics.Fluids.accel (fun τ y => U (τ, y)) t x =
      -ContinuumMechanics.Fluids.grad (h t) x)
      (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
      (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
      (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (s t : ℝ),
        (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
        (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
        ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
        (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det) ∧
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
      (hU : ContDiff ℝ 1 U) (hQ : Differentiable ℝ Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
      (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
      (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (s t : ℝ),
        (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
        (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
        ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
        (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det) := ⟨Coelestis.ContinuumMechanics.helmholtz_disk_flux_via_kelvin, Coelestis.ContinuumMechanics.helmholtz_disk_flux_of_euler⟩

/-- FL-07.21. **The Lagrangian flow of a C¹ velocity with bounded gradient is jointly C¹.** The derived
flow map is C¹ in `(t, a)`, with `∂ₜX = u(t, X)` and `∂ₐX = F`, and `F` is jointly continuous. -/
theorem lagrangian_flow_joint_C1 (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K) :
    ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
      (∀ a, X (0, a) = a) ∧
      ContDiff ℝ 1 X ∧
      (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
      (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
      (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
      Continuous (fun q : ℝ × R3 => F q.1 q.2) ∧
      (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
      (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t) := 
  Coelestis.ContinuumMechanics.lagrangian_flow_contDiff_one U hU K hK

/-- FL-07.22. **Joint C² regularity of the derived flow** of a C² velocity with bounded gradient,
with `F = ∂ₐX` jointly C¹; and the smooth flow map with injective `X(t, ·)` and positive Jacobian
(`lagrangian_flow_contDiff_two` ∧ `lagrangian_flow_smooth`, hypotheses unchanged). -/
theorem lagrangian_flow_joint_C2 :
    (∀ (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
        ∃ X : ℝ × R3 → R3, ∃ F : ℝ → R3 → (R3 →L[ℝ] R3),
        (∀ a, X (0, a) = a) ∧
        ContDiff ℝ 2 X ∧
        (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
        (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
        (∀ t a, HasFDerivAt (fun b => X (t, b)) (F t a) a) ∧
        ContDiff ℝ 1 (fun q : ℝ × R3 => F q.1 q.2) ∧
        (∀ a, F 0 a = ContinuousLinearMap.id ℝ R3) ∧
        (∀ t a e, HasDerivAt (fun s => F s a e)
        (fderiv ℝ (fun y => U (t, y)) (X (t, a)) (F t a e)) t)) ∧
    (∀ (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
        ∃ X : ℝ × R3 → R3,
        (∀ a, X (0, a) = a) ∧
        (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
        ContDiff ℝ 2 X ∧
        (∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) ∧
        (∀ t, Function.Injective fun a => X (t, a)) ∧
        (∀ t a, 0 < (materialDeformation X t a).det)) := ⟨Coelestis.ContinuumMechanics.lagrangian_flow_contDiff_two, Coelestis.ContinuumMechanics.lagrangian_flow_smooth⟩

/-- FL-07.23. **Helmholtz I and II with the C² flow map derived**, for a C² velocity with a
global spatial-gradient bound: chart-independent flux constancy, the Kelvin + Stokes disk form,
the barotropic flux form, and Cauchy's formula with vortex-line transport (compressible and
incompressible). Conjunction of the five corollaries of `HelmholtzSmoothFlowCorollaries`,
hypotheses unchanged. -/
theorem helmholtz_theorems_smooth_derived_flow :
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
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
        (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det) ∧
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : Differentiable ℝ Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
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
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det) ∧
    (∀ (U : ℝ × R3 → R3) (ρ p h Φ : ℝ × R3 → ℝ)
      (hU : ContDiff ℝ 2 U) (hh : ContDiff ℝ 2 h) (hΦ : ContDiff ℝ 2 Φ)
      (hρ : ∀ q, 0 < ρ q)
      (hMomentum : ∀ q i, ρ q * (fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i) =
      -fderiv ℝ p q (0, Pi.single i 1) - ρ q * fderiv ℝ Φ q (0, Pi.single i 1))
      (hBarotropic : ∀ q i,
      fderiv ℝ p q (0, Pi.single i 1) = ρ q * fderiv ℝ h q (0, Pi.single i 1))
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
        ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
        (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
        ∀ (S : ℝ × ℝ → R3), Differentiable ℝ S → ∀ (m : Measure (ℝ × ℝ)) (s t : ℝ),
        (∫ z, (materialFluxFrame (eulerVorticity U (t, X (t, S z)))
        (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
        (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
        ∫ z, (materialFluxFrame (eulerVorticity U (s, X (s, S z)))
        (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
        (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m) ∧
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
        ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
        (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
        ∀ (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) → ∀ s,
        (materialDeformation X t a).det • eulerVorticity U (t, X (t, a)) =
        materialDeformation X t a (eulerVorticity U (0, a)) ∧
        HasDerivAt (fun y => X (t, γ y))
        ((σ s * (materialDeformation X t (γ s)).det) •
        eulerVorticity U (t, X (t, γ s))) s) ∧
    (∀ (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ) (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
      (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
      (hIncompressible : ∀ t x,
      (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
      (K : ℝ≥0) (hK : ∀ t x, ‖fderiv ℝ (fun y => U (t, y)) x‖ ≤ K),
        ∃ X : ℝ × R3 → R3, (∀ a, X (0, a) = a) ∧
        (∀ t a, HasDerivAt (fun s => X (s, a)) (U (t, X (t, a))) t) ∧
        ∀ (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ),
        (∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) → ∀ s,
        materialDeformation X t a (eulerVorticity U (0, a)) = eulerVorticity U (t, X (t, a)) ∧
        HasDerivAt (fun y => X (t, γ y)) (σ s • eulerVorticity U (t, X (t, γ s))) s) := ⟨Coelestis.ContinuumMechanics.helmholtz_vorticity_flux_chart_independent_of_lipschitz_velocity, Coelestis.ContinuumMechanics.helmholtz_disk_flux_of_lipschitz_velocity, Coelestis.ContinuumMechanics.helmholtz_barotropic_vorticity_flux_of_lipschitz_velocity, Coelestis.ContinuumMechanics.helmholtz_vortex_lines_move_with_fluid_of_lipschitz_velocity, Coelestis.ContinuumMechanics.helmholtz_incompressible_vortex_lines_of_lipschitz_velocity⟩

/-- FL-07.24. **Reynolds' transport theorem with the flow map derived** (FL-25's
`reynolds_transport_of_smooth_flow` with its hypotheses on the flow map, namely joint C²
regularity, the flow equation, injectivity and orientation, all discharged). The measurability
and domination hypotheses on the transported quantity remain. No Euler or vorticity hypothesis
is used; this result belongs to FL-25, not FL-07. -/
theorem reynolds_transport_derived_flow (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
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
              (materialFlowDivergence b (fun t x => U (t, x))) t₀ x ∂μ) t₀ := 
  Coelestis.ContinuumMechanics.reynolds_transport_of_lipschitz_velocity U hU K hK

end Coelestis.ContinuumMechanics
