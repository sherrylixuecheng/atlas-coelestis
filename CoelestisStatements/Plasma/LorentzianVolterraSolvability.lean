import CoelestisStatements.Plasma.LorentzianForcedResponse

/-!
# PL-08 · Solvability of the Lorentzian density equation

For a continuous forcing, the retarded Volterra equation with kernel
`-ω² u exp(-a u)` has a continuous solution and determines it uniquely
on nonnegative times. This includes zero coupling. The kinetic model at
positive width and nonzero wave number has `a = w |k|`.
After multiplication by `exp(a t)`, two first-order integrating factors
construct the zero-initial-data solution of the forced oscillator for the
double primitive of the scaled density. The existing sine resolvent gives
uniqueness. Existence of the underlying kinetic distribution is separate.

Catalogue parent PL-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.Plasma

theorem lorentzian_volterra_solvability (g : ℝ → ℂ) (a ω : ℝ) (hg : Continuous g) :
    ∃ ρ : ℝ → ℂ, Continuous ρ ∧
      (∀ t : ℝ, 0 ≤ t → ρ t = g t +
        ∫ s in (0 : ℝ)..t, (-(ω : ℂ)^2) * ((t-s : ℝ) : ℂ) *
          (Real.exp (-a*(t-s)) : ℂ) * ρ s) ∧
      (∀ σ : ℝ → ℂ, Continuous σ →
        (∀ t : ℝ, 0 ≤ t → σ t = g t +
          ∫ s in (0 : ℝ)..t, (-(ω : ℂ)^2) * ((t-s : ℝ) : ℂ) *
            (Real.exp (-a*(t-s)) : ℂ) * σ s) → EqOn σ ρ (Ici 0)) := by
  sorry

end Coelestis.Plasma
