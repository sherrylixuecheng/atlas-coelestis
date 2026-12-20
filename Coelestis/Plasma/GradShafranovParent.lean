import Coelestis.Plasma.GradShafranovFluxAssembly

/-! PL-11 parent interface for regular connected flux curves.
The force-balance identities and regularity are explicit hypotheses. -/
set_option autoImplicit false
namespace Coelestis.Plasma

theorem gradShafranov_parent_flux_functions
    (F p R ψR ψZ FR FZ pR pZ velocityR velocityZ Jφ : ℝ → ℝ)
    (hR : ∀ t, 0 < R t) (hRegular : ∀ t, ψR t ≠ 0 ∨ ψZ t ≠ 0)
    (hTangent : ∀ t, ψR t * velocityR t + ψZ t * velocityZ t = 0)
    (hF : ∀ t, HasDerivAt F (FR t * velocityR t + FZ t * velocityZ t) t)
    (hp : ∀ t, HasDerivAt p (pR t * velocityR t + pZ t * velocityZ t) t)
    (μ : ℝ) (hμ : 0 < μ)
    (hBalance : ∀ t, let BR := -ψZ t / R t; let BZ := ψR t / R t; let Bφ := F t / R t
      let JR := -FZ t / (μ * R t); let JZ := FR t / (μ * R t)
      Jφ t * BZ - JZ * Bφ = pR t ∧ JR * Bφ - Jφ t * BR = pZ t ∧ JZ * BR - JR * BZ = 0) :
    F = (fun _ => F 0) ∧ p = (fun _ => p 0) :=
  gradShafranov_flux_pair_constant F p R ψR ψZ FR FZ pR pZ velocityR velocityZ Jφ
    hR hRegular hTangent hF hp μ hμ hBalance

end Coelestis.Plasma
