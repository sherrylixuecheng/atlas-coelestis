import CoelestisStatements.Plasma.GradShafranovConnectedFlux

/-!
# PL-11 · Flux functions on connected regular levels, including closed flux surfaces

**Theory.** In a static axisymmetric MHD equilibrium the toroidal field function F = R B_φ and
the pressure p are constant on every connected flux surface of the poloidal flux ψ, so they are
functions of ψ alone (the step before the Grad–Shafranov equation Δ*ψ + F F′ + μ R² p′ = 0).

**Setting and assumptions.** Meridional half-plane coordinates (R, Z) as `ℝ × ℝ`; an open
domain D with R > 0 on D (the symmetry axis is excluded); permeability μ > 0; ψ is C¹ on D; F and
p are differentiable on D; the field is B = (−ψ_Z/R, F/R, ψ_R/R) and the poloidal current is
J = (−F_Z/(μR), J_φ, F_R/(μR)), and the three components of the static force balance J × B = ∇p
hold on D. Regularity (explicit): ∇ψ ≠ 0 at every point of D. Every level set of ψ in D is
preconnected.

**Version.** This removes the transverse hypothesis ψ_Z ≠ 0 of PL-39, which excludes closed
nested flux surfaces. With only ∇ψ ≠ 0 the result covers the tokamak case on any annular region
of nested closed flux surfaces around (but not containing) the magnetic axis; the test file
checks it for circular surfaces (R − 2)² + Z² = c, 0 < c < 1.

**Proof sketch.** At a point with ψ_R ≠ 0 apply the PL-39 local lemma after exchanging the
two coordinates; the toroidal balance and the poloidal balance make dF and dp parallel to dψ
wherever dψ ≠ 0; local constancy on a preconnected level is global.

**Not covered.** The magnetic axis and other critical points of ψ, disconnected levels,
existence of nested flux surfaces, and the Grad–Shafranov equation itself (PL-29).

Catalogue id: PL-11. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set
open scoped Topology

/-- A parallel differential implies local constancy on a level of ψ through any point
where dψ ≠ 0. -/
theorem gradShafranov_locally_constant_on_regular_level
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (x : ℝ × ℝ) (hx : x ∈ D) (hRegular : fderiv ℝ ψ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ψ y = ψ x → F y = F x := by
  sorry

/-- A pressure or toroidal-field scalar with differential parallel to dψ factors through ψ on a
domain where dψ never vanishes and every level is preconnected. -/
theorem gradShafranov_factor_through_regular_levels
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (hRegular : ∀ x ∈ D, fderiv ℝ ψ x ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c}) :
    ∃ G : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) := by
  sorry

/-- **PL-11 (flux functions on regular connected levels).** The cylindrical static force
balances imply that the toroidal field function F and the pressure p are functions of ψ on an
open domain away from the axis where ∇ψ never vanishes and every level of ψ is preconnected;
closed nested flux surfaces are allowed. -/
theorem gradShafranov_flux_functions_of_regular_static_balance
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p Jφ : ℝ × ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : ∀ x ∈ D, 0 < x.1)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hRegular : ∀ x ∈ D, fderiv ℝ ψ x ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c})
    (hBalance : ∀ x ∈ D,
      let BR := -fderiv ℝ ψ x (0, 1) / x.1
      let BZ := fderiv ℝ ψ x (1, 0) / x.1
      let Bφ := F x / x.1
      let JR := -fderiv ℝ F x (0, 1) / (μ * x.1)
      let JZ := fderiv ℝ F x (1, 0) / (μ * x.1)
      Jφ x * BZ - JZ * Bφ = fderiv ℝ p x (1, 0) ∧
        JR * Bφ - Jφ x * BR = fderiv ℝ p x (0, 1) ∧ JZ * BR - JR * BZ = 0) :
    ∃ G P : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x) := by
  sorry

end Coelestis.Plasma
