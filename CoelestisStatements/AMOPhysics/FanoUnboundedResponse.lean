import CoelestisStatements.AMOPhysics.FanoUnboundedCauchy
import CoelestisStatements.AMOPhysics.FanoProfile

/-!
# AM-28 · Driven Fano response on an unbounded continuum

A real discrete state couples to a measurable continuum containing a
symmetric neighborhood of the observation energy. The three spectral
densities are integrable on the continuum. The core self-energy and
mixed-drive principal values are supplied; separated tails contribute
ordinary real integrals to these two shifts. The positive-regulator
solution uses full-continuum Cauchy integrals. Its absorption includes
the imaginary contribution of the direct continuum density under
continuity alone.

Catalogue: AM-28. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Driven solutions on the full continuum and the two absorption regimes
at positive on-shell half-width. -/
theorem fano_unbounded_conditional_pv_response (E d x D Scc Sct : ℝ) (Ω : Set ℝ)
    (c τ : ℝ → ℝ) (hD : 0 < D) (hΩ : MeasurableSet Ω)
    (hcore : Ioc (x - D) (x + D) ⊆ Ω) (hc : Continuous c) (hτ : Continuous τ)
    (hcx : c x ≠ 0)
    (hc2 : IntegrableOn (fun u => c u ^ 2) Ω) (hct : IntegrableOn (fun u => c u * τ u) Ω)
    (ht2 : IntegrableOn (fun u => τ u ^ 2) Ω)
    (hscc : fanoFiniteBandPV (x - D) (x + D) x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV (x - D) (x + D) x (fun u => c u * τ u) Sct) :
    let T := Ω \ Ioc (x - D) (x + D)
    let Δ := Scc + ∫ u in T, c u ^ 2 / (x - u)
    let Γ := Real.pi * c x ^ 2
    let P := d + (Sct + ∫ u in T, c u * τ u / (x - u))
    let X := x - E - Δ
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in Ω, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      (τ x ≠ 0 →
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in Ω, (τ u : ℂ) * ψ r u).im) /
          (Real.pi * τ x ^ 2)) (𝓝[>] 0)
          (𝓝 (fanoProfile (P / (Real.pi * c x * τ x)) (X / Γ)))) ∧
      (τ x = 0 →
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in Ω, (τ u : ℂ) * ψ r u).im))
          (𝓝[>] 0) (𝓝 (P ^ 2 * Γ / (X ^ 2 + Γ ^ 2)))) := by
  sorry

end Coelestis.AMOPhysics
