import CoelestisStatements.Plasma.GradShafranovConnectedFlux

/-!
# PL-11 · Local Grad–Shafranov flux-function assembly

On a supplied regular connected axisymmetric flux curve, the static force-balance
identities imply that the toroidal flux F and pressure p are constant along the
curve. The curve, its regularity, and the cylindrical field and current jets are
inputs. This statement does not construct global flux surfaces, handle the axis
or critical points, or derive the supplied balance equations from the full MHD
system.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

theorem gradShafranov_flux_pair_constant
    (F p R ψR ψZ FR FZ pR pZ velocityR velocityZ Jφ : ℝ → ℝ)
    (hR : ∀ t, 0 < R t) (hRegular : ∀ t, ψR t ≠ 0 ∨ ψZ t ≠ 0)
    (hTangent : ∀ t, ψR t * velocityR t + ψZ t * velocityZ t = 0)
    (hF : ∀ t, HasDerivAt F (FR t * velocityR t + FZ t * velocityZ t) t)
    (hp : ∀ t, HasDerivAt p (pR t * velocityR t + pZ t * velocityZ t) t)
    (μ : ℝ) (hμ : 0 < μ)
    (hBalance : ∀ t, let BR := -ψZ t / R t; let BZ := ψR t / R t; let Bφ := F t / R t
      let JR := -FZ t / (μ * R t); let JZ := FR t / (μ * R t)
      Jφ t * BZ - JZ * Bφ = pR t ∧ JR * Bφ - Jφ t * BR = pZ t ∧ JZ * BR - JR * BZ = 0) :
    F = (fun _ => F 0) ∧ p = (fun _ => p 0) := by sorry

end Coelestis.Plasma

namespace Coelestis.Plasma

/-- Conditional parent-facing assembly on an open transverse domain.
The flux-function conclusion is combined here with the supplied static balance;
the pointwise Grad–Shafranov scalar reduction remains the separate PL-29.1 result.
-/
theorem gradShafranov_conditional_flux_assembly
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
    ∃ G P : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x) := by sorry

end Coelestis.Plasma
