import CoelestisStatements.Plasma.GradShafranovFluxChart

/-!
# PL-11 · Flux functions on connected regular levels

On an open meridional domain with a transverse flux coordinate, a scalar
whose differential is parallel to dψ is locally constant on each level.
The graph chart supplies a neighborhood in the level and differentiating
along the graph gives zero derivative. On a preconnected level, local
constancy is global, so the scalar factors through ψ. Applying this to
both pressure and toroidal flux gives their global representation on
such a domain. Critical and disconnected levels require more data.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter Set Metric
open scoped Topology

/-- A parallel differential implies local constancy on a regular flux level. -/
theorem gradShafranov_locally_constant_on_level
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (x : ℝ × ℝ) (hx : x ∈ D) (hTransverse : fderiv ℝ ψ x (0, 1) ≠ 0) :
    ∀ᶠ y in 𝓝 x, ψ y = ψ x → F y = F x := by
  sorry

/-- A pressure or toroidal-flux scalar factors through poloidal flux
on a domain whose regular level sets are preconnected. -/
theorem gradShafranov_factor_through_connected_levels
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x) (hF : ∀ x ∈ D, DifferentiableAt ℝ F x)
    (hparallel : ∀ x ∈ D, ∃ a : ℝ, fderiv ℝ F x = a • fderiv ℝ ψ x)
    (hTransverse : ∀ x ∈ D, fderiv ℝ ψ x (0, 1) ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c}) :
    ∃ G : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) := by
  sorry

/-- Differential factorization for both pressure and toroidal flux
on a regular domain with connected levels. -/
theorem gradShafranov_connected_flux_functions
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p : ℝ × ℝ → ℝ)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hTransverse : ∀ x ∈ D, fderiv ℝ ψ x (0, 1) ≠ 0)
    (hConnected : ∀ c : ℝ, IsPreconnected {x ∈ D | ψ x = c})
    (hDet : ∀ x ∈ D,
      fderiv ℝ ψ x (1, 0) * fderiv ℝ F x (0, 1) =
        fderiv ℝ ψ x (0, 1) * fderiv ℝ F x (1, 0) ∧
      fderiv ℝ ψ x (1, 0) * fderiv ℝ p x (0, 1) =
        fderiv ℝ ψ x (0, 1) * fderiv ℝ p x (1, 0)) :
    ∃ G P : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x) := by
  sorry

/-- The cylindrical static balances themselves imply the two flux functions
under the regular connected-level hypotheses. -/
theorem gradShafranov_flux_functions_of_static_balance
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p Jφ : ℝ × ℝ → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hR : ∀ x ∈ D, 0 < x.1)
    (hψ : ∀ x ∈ D, ContDiffAt ℝ 1 ψ x)
    (hF : ∀ x ∈ D, DifferentiableAt ℝ F x) (hp : ∀ x ∈ D, DifferentiableAt ℝ p x)
    (hTransverse : ∀ x ∈ D, fderiv ℝ ψ x (0, 1) ≠ 0)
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
