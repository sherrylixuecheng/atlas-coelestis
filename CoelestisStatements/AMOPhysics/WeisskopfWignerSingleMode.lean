import CoelestisStatements.AMOPhysics.JaynesCummings
import CoelestisStatements.AMOPhysics.WeisskopfWigner

/-!
# AM-07 · A lossless single resonant mode gives full transfer and return

Use the vacuum block of the resonant Jaynes–Cummings model, with one lossless cavity mode,
positive coupling `g`, and the initial state `|e, 0⟩`. The first component is the excited-atom
amplitude. The AM-11 vacuum Rabi formula gives zero excited population at `π/(2g)` and unit
excited population at `π/g`. The latter is incompatible with any strictly positive exponential
population decay rate, even when the amplitude is allowed a free oscillatory phase.

This example concerns a single mode and retains the assumptions of the rotating-wave excitation
block. The continuum and weak-coupling hypotheses used for a Markov limit are outside the example.
Source model: Jaynes and Cummings (1963), DOI `10.1109/PROC.1963.1664`.
Catalogue id: AM-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Complex Matrix

/-- The atom transfers its excitation to the cavity and then recovers unit excited population. -/
theorem weisskopfWigner_singleMode_transfer_return (ω g : ℝ) (hg : 0 < g)
    (ψ : ℝ → Fin 2 → ℂ)
    (hSchr : ∀ t, HasDerivAt ψ (-I • ((jcBlock ω ω g 0).map Complex.ofReal *ᵥ ψ t)) t)
    (hInit : ψ 0 = ![1, 0]) :
    Complex.normSq (ψ (Real.pi / (2 * g)) 0) = 0 ∧
      Complex.normSq (ψ (Real.pi / g) 0) = 1 := by
  sorry

/-- No positive Weisskopf–Wigner decay rate describes this exact survival amplitude. -/
theorem weisskopfWigner_singleMode_not_exponential (ω g Γ ω₀ : ℝ)
    (hg : 0 < g) (hΓ : 0 < Γ) (ψ : ℝ → Fin 2 → ℂ)
    (hSchr : ∀ t, HasDerivAt ψ (-I • ((jcBlock ω ω g 0).map Complex.ofReal *ᵥ ψ t)) t)
    (hInit : ψ 0 = ![1, 0]) :
    ¬ (∀ t : ℝ, 0 ≤ t → ψ t 0 = Complex.exp (-(Γ : ℂ) / 2 * t - (ω₀ : ℂ) * t * I)) := by
  sorry

end Coelestis.AMOPhysics
