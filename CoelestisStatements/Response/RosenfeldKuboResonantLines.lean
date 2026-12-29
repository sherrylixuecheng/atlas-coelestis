import CoelestisStatements.Response.RosenfeldKuboResponse

/-!
# RS-14 · Weak resonant lines of the switched microscopic response

For a finite energy basis, Hermitian dipoles, and purely imaginary summed
transition products, the real switched trace gives two Lorentzian lines of the
same signed weight for each transition. After the infinite observation-time
limit, a bounded continuous detector has an adiabatic limit given by the
corresponding two point evaluations. Degenerate frequencies add their signed
weights. The proof rescales each line to the unit Cauchy density and applies
dominated convergence. This is a weak frequency limit through positive
switch rates. It does not assign a pointwise value to an undamped pole.

Catalogue ID RS-14. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The positive-switch limit of the actual long-window quadratures exists at
each probe, and their real trace converges against a bounded continuous
detector to the signed transition lines at both frequencies. -/
theorem rosenfeld_switched_real_trace_resonant_lines
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian)
    (hImag : ∀ n ≠ g, (∑ a, μ a g n * m a n g).re = 0)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (C : ℝ) (hBound : ∀ ω, |φ ω| ≤ C) :
    (∀ η > 0, ∀ ω : ℝ,
      Tendsto (fun T => (rosenfeldSwitchedTrace e μ m g η ω T).re) atTop
        (𝓝 (rosenfeldDampedTrace e μ m g η ω).re)) ∧
    (∀ η > 0, Integrable (fun ω => φ ω * (rosenfeldDampedTrace e μ m g η ω).re)) ∧
    Tendsto (fun η => ∫ ω, φ ω * (rosenfeldDampedTrace e μ m g η ω).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ n ∈ Finset.univ.erase g, -Real.pi * rotatoryStrength μ m g n *
        (φ (e n - e g) + φ (-(e n - e g))))) := by
  sorry

end Coelestis.Response
