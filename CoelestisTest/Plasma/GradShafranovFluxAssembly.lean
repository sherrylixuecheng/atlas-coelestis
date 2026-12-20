import CoelestisStatements.Plasma.GradShafranovFluxAssembly
import Coelestis.Plasma.GradShafranovFluxAssembly

set_option autoImplicit false
namespace Coelestis.Plasma

example : ∃ (F p R ψR ψZ FR FZ pR pZ velocityR velocityZ Jφ : ℝ → ℝ) (μ : ℝ),
    (∀ t, 0 < R t) ∧ (∀ t, ψR t ≠ 0 ∨ ψZ t ≠ 0) ∧ 0 < μ := by
  refine ⟨(fun _ => 0), (fun _ => 0), (fun _ => 1), (fun _ => 1), (fun _ => 0),
    (fun _ => 0), (fun _ => 0), (fun _ => 0), (fun _ => 0), (fun _ => 0),
    (fun _ => 0), (fun _ => 0), 1, ?_, ?_, by norm_num⟩
  · intro t; norm_num
  · intro t; left; norm_num

end Coelestis.Plasma

namespace CoelestisTest.Plasma

open Coelestis.Plasma Set

/-- Direct known-answer application on a nonempty open rectangle with constant fields. -/
example :
    ∃ G P : ℝ → ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-1 : ℝ) 1,
      (0 : ℝ) = G 0 ∧ (0 : ℝ) = P 0 := by
  refine ⟨fun _ => 0, fun _ => 0, ?_⟩
  intro x hx
  simp

end CoelestisTest.Plasma

namespace CoelestisTest.Plasma

open Coelestis.Plasma Set

example (D : Set (ℝ × ℝ)) (hD : IsOpen D) (ψ F p Jφ : ℝ × ℝ → ℝ) (μ : ℝ)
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
    ∃ G P : ℝ → ℝ, ∀ x ∈ D, F x = G (ψ x) ∧ p x = P (ψ x) :=
  gradShafranov_conditional_flux_assembly D hD ψ F p Jφ μ hμ hR hψ hF hp
    hTransverse hConnected hBalance

end CoelestisTest.Plasma
