import CoelestisStatements.ContinuumMechanics.HelmholtzTubeStrength
import CoelestisStatements.ContinuumMechanics.HelmholtzVortexFlow
import CoelestisStatements.Plasma.IdealMHDMaterialFlux

/-!
# FL-07 · Helmholtz's vortex theorems from the barotropic Euler equations

**Theory.** For a smooth inviscid flow whose acceleration is a gradient (barotropic Euler with a
conservative body force), vorticity ω = ∇ × u satisfies ∇·ω = 0 and ωₜ = ∇ × (u × ω). Hence
(Helmholtz 1858) vortex lines move with the fluid, the vorticity flux through every material
surface is constant in time, and the strength of a vortex tube is the same at every cross-section.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³`, `(t, x) ↦ u(t, x)`, of class C² on all
of space-time. The momentum equation is supplied in one of two forms, both as explicit hypotheses:
* gradient form `uₜ + (u·∇)u = −∇Q` with a C² acceleration potential `Q` (`hEuler`);
* barotropic form `ρ (uₜ + (u·∇)u) = −∇p − ρ∇Φ` with density `ρ > 0`, a C² body potential `Φ`, and a
  C² specific enthalpy `h` with `∇p = ρ∇h` (`hMomentum`, `hBarotropic`); then `Q = h + Φ`.
Vorticity is defined as the curl of the spatial Jacobian (`eulerVorticity`). For the material
statements a C² flow map `X(t, a)` with `∂ₜX = u(t, X)` (and `X(0, a) = a` where needed) is given;
the material surface is a differentiable parametrization `S` of labels integrated against an
arbitrary measure on the label plane. Incompressibility is not assumed except in
`helmholtz_incompressible_vortex_lines`.

**Derived here (no step assumed).**
* `euler_jet_vorticity_induction`: at the level of jets, the curl of the space-differentiated
  Euler equation is the curl of the cross-product jet (u × ω), and the vorticity jet is
  trace-free, using only symmetry of second derivatives.
* `euler_vorticity_equation`: ∇·ω = 0 and ωₜ = ∇ × (u × ω) at every point, from the C² Euler
  fields (symmetry of second derivatives via Mathlib's `ContDiffAt.isSymmSndFDerivAt`).
* `euler_vorticity_stretching`: the vortex-stretching law ωₜ + (u·∇)ω = (ω·∇)u − (∇·u)ω, i.e.
  Dω/Dt = (ω·∇)u for incompressible flow; `euler_vorticity_stretching_along_flow`: the same law
  along trajectories of the flow map.
* `helmholtz_vorticity_flux_conserved` and the headline `helmholtz_barotropic_vorticity_flux`:
  the vorticity flux through a transported surface is the same at any two times (second theorem).
* `helmholtz_vortex_lines_move_with_fluid`: J ω(t, X(t, a)) = F ω(0, a) with F = ∂ₐX and
  J = det F (Cauchy's vorticity formula for compressible barotropic flow), and an integral curve
  of the initial vorticity is carried to a curve tangent to the current vorticity (first theorem);
  `helmholtz_incompressible_vortex_lines`: the incompressible case with J omitted.
* `euler_vorticity_divergence_free` and `helmholtz_euler_tube_strength`: ∇·(∇ × u) = 0 for C² u,
  and the tube strength of ∇ × u is equal at both ends of a C²-parametrized vortex tube whose
  lateral faces are vortex surfaces (third theorem, by FL-62).

**Proof sketch.** Differentiate the Euler identity in space (uniqueness of Fréchet derivatives),
take the antisymmetric part, and cancel second derivatives by symmetry; the resulting induction
equation feeds Alfvén's frozen-flux argument (`ideal_mhd_flux_of_smooth_flow`, PL-06 draft), the
material-stretching identity and the linear-ODE uniqueness used for the Cauchy formula.

**Not covered.** Existence, uniqueness or global regularity of Euler solutions and of the flow map;
viscous, baroclinic or non-conservatively forced flows; weak solutions; Kelvin's circulation
theorem itself (FL-08) and the Stokes-theorem route to flux constancy; embedded-surface change of
variables for the flux integral; tubes not parametrized by a square (see FL-62).

Catalogue id: FL-07 (with FL-47 and FL-62). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Coelestis.Plasma MeasureTheory Matrix Set
open scoped BigOperators Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- Vorticity ω = ∇ × u of a time-dependent velocity field `U (t, x)`: the curl of its spatial
Jacobian. -/
noncomputable def eulerVorticity (U : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (q : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => U (q.1, y)) q.2))

/-- Spatial gradient of the vorticity computed from second spatial derivatives of velocity,
`H i j k = ∂ₖ∂ⱼ uᵢ`: entry `(m, k)` is `∂ₖ ωₘ`. -/
noncomputable def jetVorticityGradient (H : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m k => cartesianCurl (Matrix.of fun i j => H i j k) m

/-- Jet form of the vorticity equation: if the space-differentiated Euler equation holds for
symmetric second derivatives `H` of velocity and `P` of the acceleration potential, then the
vorticity jet is trace-free and the curl of `∂ₜ∇u` equals the curl of the jet of `u × ω`. -/
theorem euler_jet_vorticity_induction
    (u : Fin 3 → ℝ) (A At P : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j k, H i j k = H i k j) (hP : ∀ i j, P i j = P j i)
    (hEuler : ∀ i j, At i j + ∑ k, (A k j * A i k + u k * H i k j) = -(P i j)) :
    (jetVorticityGradient H).trace = 0 ∧
      cartesianCurl At =
        cartesianCurl (inductionCrossGradient u (cartesianCurl A) A (jetVorticityGradient H)) := by
  sorry

/-- Vorticity equation derived from the Euler equations with a gradient acceleration:
`∇·ω = 0` and `ωₜ = ∇ × (u × ω)` at every point. -/
theorem euler_vorticity_equation (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    (patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x)).trace = 0 ∧
      fderiv ℝ (eulerVorticity U) (t, x) (1, 0) =
        cartesianCurl (patchDeformationMatrix
          (fderiv ℝ (fun y => U (t, y) ⨯₃ eulerVorticity U (t, y)) x)) := by
  sorry

/-- Vortex-stretching law in Eulerian form: `ωₜ + (u·∇)ω = (ω·∇)u − (∇·u)ω`. -/
theorem euler_vorticity_stretching (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    fderiv ℝ (eulerVorticity U) (t, x) (1, 0) +
        patchDeformationMatrix (fderiv ℝ (fun y => eulerVorticity U (t, y)) x) *ᵥ U (t, x) =
      patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x) *ᵥ eulerVorticity U (t, x) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace •
          eulerVorticity U (t, x) := by
  sorry

/-- Vortex-stretching law along trajectories of the flow map:
`d/dt ω(t, X(t, a)) = (∇u) ω − (∇·u) ω`. -/
theorem euler_vorticity_stretching_along_flow (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a))) (τ : ℝ) (a : R3) :
    HasDerivAt (fun σ => eulerVorticity U (σ, X (σ, a)))
      (fderiv ℝ (fun y => U (τ, y)) (X (τ, a)) (eulerVorticity U (τ, X (τ, a))) -
        (patchDeformationMatrix (fderiv ℝ (fun y => U (τ, y)) (X (τ, a)))).trace •
          eulerVorticity U (τ, X (τ, a))) τ := by
  sorry

/-- Helmholtz's second theorem for Euler flow with a gradient acceleration: the vorticity flux
through a material surface is the same at any two times. -/
theorem helmholtz_vorticity_flux_conserved (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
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
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  sorry

/-- Helmholtz's second theorem for barotropic Euler flow with a conservative body force: the
vorticity flux through a material surface is the same at any two times. -/
theorem helmholtz_barotropic_vorticity_flux (U : ℝ × R3 → R3) (ρ p h Φ : ℝ × R3 → ℝ)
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
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  sorry

/-- Helmholtz's first theorem for incompressible Euler flow: Cauchy's vorticity formula
`F ω₀ = ω(t, X)` and transport of initial vortex lines to curves tangent to `ω(t, ·)`. -/
theorem helmholtz_incompressible_vortex_lines (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 2 U) (hQ : ContDiff ℝ 2 Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (hIncompressible : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => U (t, y)) x)).trace = 0)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (hzero : ∀ a, X (0, a) = a)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (t : ℝ) (a : R3) (γ : ℝ → R3) (σ : ℝ → ℝ)
    (hγ : ∀ s, HasDerivAt γ (σ s • eulerVorticity U (0, γ s)) s) (s : ℝ) :
    materialDeformation X t a (eulerVorticity U (0, a)) = eulerVorticity U (t, X (t, a)) ∧
      HasDerivAt (fun y => X (t, γ y)) (σ s • eulerVorticity U (t, X (t, γ s))) s := by
  sorry

/-- The curl of a C² velocity field is divergence-free. -/
theorem euler_vorticity_divergence_free (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U)
    (t : ℝ) (x : R3) :
    vectorFieldDivergence (fun y => eulerVorticity U (t, y)) x = 0 := by
  sorry

/-- Helmholtz's third theorem for the vorticity of a C² velocity field: equal strength at both
ends of a C²-parametrized vortex tube whose lateral faces are vortex surfaces. -/
theorem helmholtz_euler_tube_strength (U : ℝ × R3 → R3) (hU : ContDiff ℝ 2 U) (t : ℝ)
    (Φ : R3 → R3) (s₀ s₁ : ℝ) (W : Set R3)
    (hle : s₀ ≤ s₁) (hWopen : IsOpen W) (hBox : vortexTubeBox s₀ s₁ ⊆ W)
    (hΦ : ContDiffOn ℝ 2 Φ W)
    (hSideU : ∀ p ∈ vortexTubeBox s₀ s₁, (p 1 = 0 ∨ p 1 = 1) →
      eulerVorticity U (t, Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 2 p) = 0)
    (hSideV : ∀ p ∈ vortexTubeBox s₀ s₁, (p 2 = 0 ∨ p 2 = 1) →
      eulerVorticity U (t, Φ p) ⬝ᵥ (tubePartial Φ 0 p ⨯₃ tubePartial Φ 1 p) = 0) :
    vortexTubeStrength (fun y => eulerVorticity U (t, y)) Φ s₀ =
      vortexTubeStrength (fun y => eulerVorticity U (t, y)) Φ s₁ := by
  sorry

/-- Helmholtz's first theorem for Euler flow with a gradient acceleration (compressible allowed):
`J ω(t, X(t, a)) = F ω(0, a)`, and integral curves of the initial vorticity are carried to
curves tangent to the current vorticity. -/
theorem helmholtz_vortex_lines_move_with_fluid (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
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
        ((σ s * (materialDeformation X t (γ s)).det) • eulerVorticity U (t, X (t, γ s))) s := by
  sorry

end Coelestis.ContinuumMechanics
