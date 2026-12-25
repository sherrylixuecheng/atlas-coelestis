import CoelestisStatements.ContinuumMechanics.HelmholtzEulerVorticity
import ContinuumMechanics.Fluids.Ideal

/-!
# FL-07 · Helmholtz's second theorem by the Kelvin + Stokes route

**Theory.** The classical proof of Helmholtz's second vortex theorem: by Stokes' theorem the
vorticity flux through a surface equals the circulation around its boundary, and by Kelvin's
circulation theorem (FL-08, imported from lean-mechanics) the circulation around a material loop
is constant. `HelmholtzEulerVorticity` proves flux constancy by the Cauchy/Alfvén route instead;
this module supplies the Stokes step and the Kelvin route.

**Setting and assumptions.** Velocity `U : ℝ × ℝ³ → ℝ³` of class C¹, flow map `X` of class C²
with `∂ₜX = U(t, X)`. Vorticity is the curl of the spatial Jacobian (`eulerVorticity`). Surfaces
are C² label maps; flux is the iterated parameter integral of `det[∇×u, ∂ᵤS, ∂ᵥS]`. For the
Kelvin step the acceleration is a gradient, `Dv/Dt = −∇h` with each `h(t, ·)` differentiable,
in the vendored form `accel v = −grad h` of FL-08.

**Derived here.**
* `stokes_rectangle`: Stokes' theorem on a rectangle of labels, from Mathlib's divergence
  theorem on a box (`integral2_divergence_prod_of_hasFDerivAt`), the pointwise identity
  `∂ₓ(u·∂ᵧS) − ∂ᵧ(u·∂ₓS) = det[∇×u, ∂ₓS, ∂ᵧS]` and symmetry of second derivatives of `S`.
* `stokes_disk`: the disk case for a polar chart (`2π`-periodic edges cancel, the centre edge
  has zero length).
* `material_disk_flux_eq_circulation`: the vorticity flux through the transported disk patch
  equals FL-08's circulation around its material boundary loop.
* `helmholtz_disk_flux_via_kelvin`: flux constancy through transported disk patches, from Stokes
  plus FL-08's `circulation_const`.
* `euler_accel_eq_neg_grad`: the Euler hypothesis `hEuler` of `HelmholtzEulerVorticity` gives
  FL-08's `accel v = −grad h` with `h = Q(t, ·)`.
* `helmholtz_disk_flux_of_euler` (headline): the Kelvin + Stokes route in the Euler form used
  throughout FL-07; only C¹ velocity and differentiable `Q` are needed.

**Not covered.** Existence or regularity of Euler solutions and of the flow map (here
hypotheses; see `HelmholtzLagrangianFlow` for the derived flow, which is not jointly C²);
general embedded surfaces with several boundary components; surfaces other than disk patches
(the square patches of `HelmholtzEulerVorticity` are not closed by a single loop).

Catalogue id: FL-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Coelestis.Plasma MeasureTheory Set Real
open scoped Matrix

local notation "R3" => (Fin 3 → ℝ)

/-- **Stokes' theorem on a rectangle of labels.** For a C¹ field `u` on ℝ³ and a C² map
`S : ℝ² → ℝ³`, the signed flux of `∇ × u` through `S([a₁, b₁] × [a₂, b₂])` equals the line
integral of `u` around the image of the boundary (four sides, counter-clockwise). -/
theorem stokes_rectangle (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
    (hS : ContDiff ℝ 2 S) (a₁ b₁ a₂ b₂ : ℝ) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂,
      (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S (x, y)))))
        (fderiv ℝ S (x, y) (1, 0)) (fderiv ℝ S (x, y) (0, 1))).det) =
      (∫ x in a₁..b₁, u (S (x, a₂)) ⬝ᵥ fderiv ℝ S (x, a₂) (1, 0)) -
        (∫ x in a₁..b₁, u (S (x, b₂)) ⬝ᵥ fderiv ℝ S (x, b₂) (1, 0)) +
        (∫ y in a₂..b₂, u (S (b₁, y)) ⬝ᵥ fderiv ℝ S (b₁, y) (0, 1)) -
        ∫ y in a₂..b₂, u (S (a₁, y)) ⬝ᵥ fderiv ℝ S (a₁, y) (0, 1) := by
  sorry

/-- Polar chart of the unit disk of labels, `(r, θ) ↦ P(r cos θ, r sin θ)`. -/
noncomputable def polarPatch (P : ℝ × ℝ → R3) (w : ℝ × ℝ) : R3 :=
  P (w.1 * Real.cos w.2, w.1 * Real.sin w.2)

/-- **Stokes' theorem for a disk patch.** For a C¹ field `u` and a C² map `S` of the
`(r, θ)` plane that is `2π`-periodic in `θ` on the edge pair and constant on `r = 0`, the signed
flux of `∇ × u` over `[0, 1] × [0, 2π]` equals the circulation of `u` around `θ ↦ S(1, θ)`. -/
theorem stokes_disk (u : R3 → R3) (hu : ContDiff ℝ 1 u) (S : ℝ × ℝ → R3)
    (hS : ContDiff ℝ 2 S) (hper : ∀ r, S (r, 2 * π) = S (r, 0))
    (hcenter : ∀ θ, S (0, θ) = S (0, 0)) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (cartesianCurl (patchDeformationMatrix (fderiv ℝ u (S (r, θ)))))
        (fderiv ℝ S (r, θ) (1, 0)) (fderiv ℝ S (r, θ) (0, 1))).det) =
      ∫ θ in (0 : ℝ)..(2 * π), u (S (1, θ)) ⬝ᵥ fderiv ℝ S (1, θ) (0, 1) := by
  sorry

/-- **Stokes step of the Kelvin route.** The vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, equals the circulation (in the sense of FL-08) of the
velocity around its material boundary loop `σ ↦ X(t, P(cos 2πσ, sin 2πσ))`. -/
theorem material_disk_flux_eq_circulation (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X) (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
      ContinuumMechanics.Fluids.circulation (fun τ x => U (τ, x))
        (fun τ σ => X (τ, polarPatch P (1, 2 * π * σ))) t := by
  sorry

/-- **Helmholtz's second theorem by the Kelvin + Stokes route, for disk patches.** For a C¹
velocity whose acceleration is a gradient (`Dv/Dt = −∇h`, the hypothesis of Kelvin's theorem
FL-08) and a C² flow map, the vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, is the same at all times: by Stokes it equals the
circulation around the material boundary loop, which is constant by Kelvin's theorem. -/
theorem helmholtz_disk_flux_via_kelvin (U : ℝ × R3 → R3) (hU : ContDiff ℝ 1 U)
    (h : ℝ → R3 → ℝ) (hh : ∀ t, Differentiable ℝ (h t))
    (hacc : ∀ t x, ContinuumMechanics.Fluids.accel (fun τ y => U (τ, y)) t x =
      -ContinuumMechanics.Fluids.grad (h t) x)
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det := by
  sorry

/-- The Euler equations with a gradient acceleration, in the form `hEuler` of
`HelmholtzEulerVorticity`, give FL-08's hypothesis `accel v = −grad h` with `h(t, ·) = Q(t, ·)`. -/
theorem euler_accel_eq_neg_grad (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : Differentiable ℝ U) (hQ : Differentiable ℝ Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (t : ℝ) (x : R3) :
    ContinuumMechanics.Fluids.accel (fun τ y => U (τ, y)) t x =
      -ContinuumMechanics.Fluids.grad (fun y => Q (t, y)) x := by
  sorry

/-- **Helmholtz's second theorem by the Kelvin + Stokes route, Euler form.** For a C¹ velocity
satisfying the Euler equations with a gradient acceleration `uₜ + (u·∇)u = −∇Q` (`Q`
differentiable) and a C² flow map, the vorticity flux through the transported disk patch
`X(t, P(r cos θ, r sin θ))`, `0 ≤ r ≤ 1`, is the same at all times. -/
theorem helmholtz_disk_flux_of_euler (U : ℝ × R3 → R3) (Q : ℝ × R3 → ℝ)
    (hU : ContDiff ℝ 1 U) (hQ : Differentiable ℝ Q)
    (hEuler : ∀ q i, fderiv ℝ U q (1, 0) i + fderiv ℝ U q (0, U q) i =
      -fderiv ℝ Q q (0, Pi.single i 1))
    (X : ℝ × R3 → R3) (hX : ContDiff ℝ 2 X)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = U (t, X (t, a)))
    (P : ℝ × ℝ → R3) (hP : ContDiff ℝ 2 P) (s t : ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (t, X (t, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (t, polarPatch P w)) (r, θ) (0, 1))).det) =
    ∫ r in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * π),
      (materialFluxFrame (eulerVorticity U (s, X (s, polarPatch P (r, θ))))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (1, 0))
        (fderiv ℝ (fun w => X (s, polarPatch P w)) (r, θ) (0, 1))).det := by
  sorry

end Coelestis.ContinuumMechanics
