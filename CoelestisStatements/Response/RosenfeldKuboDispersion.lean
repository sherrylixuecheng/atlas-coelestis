import CoelestisStatements.Response.RosenfeldKuboResponse
import CoelestisStatements.Spectroscopy.KramersKronigAnalytic

/-! # RS-14 and SP-08 · Dispersion of the switched microscopic Rosenfeld trace

For a finite stationary reference state and positive switching, extend the
actual two-quadrature response to the closed upper frequency half-plane by
adding the imaginary frequency to the observation-window switch rate.
The resulting two-pole response is holomorphic at and above every real
observation frequency, and decays uniformly in the closed upper half-plane.
The checked Kramers–Kronig theorem therefore gives both signed principal-value
relations, with independent outer and inner cutoffs, for the actual
positive-switch trace. The switch is held strictly positive throughout. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Upper-frequency continuation at positive switch rate η. -/
noncomputable def rosenfeldUpperTrace (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ)
    (g : ι) (η : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.univ.erase g,
    ((∑ a, μ a g n * m a n g) / ((((e n - e g : ℝ) : ℂ) - η * Complex.I) - z) +
     (∑ a, μ a n g * m a g n) / ((((e n - e g : ℝ) : ℂ) + η * Complex.I) + z))

/-- For a complex probe in the closed upper half-plane, the actual
finite-history trace uses its real frequency and the adjusted real switch. -/
theorem rosenfeld_upperTrace_tendsto_atTop
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η : ℝ) (hη : 0 < η) (z : ℂ) (hz : 0 ≤ z.im) :
    Tendsto (rosenfeldSwitchedTrace e μ m g (η + z.im) z.re) atTop
      (𝓝 (rosenfeldUpperTrace e μ m g η z)) := by
  sorry

/-- The finite positive-switch microscopic trace satisfies both
Kramers–Kronig component relations, including at undamped resonances. -/
theorem rosenfeld_dampedTrace_kramersKronig
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η : ℝ) (hη : 0 < η) (ω : ℝ) :
    let χ := rosenfeldDampedTrace e μ m g η
    Tendsto (fun p : ℝ × ℝ => (Coelestis.Spectroscopy.dispersionCutoff χ ω p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (χ ω).re)) ∧
      Tendsto (fun p : ℝ × ℝ => (Coelestis.Spectroscopy.dispersionCutoff χ ω p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * (χ ω).im)) := by
  sorry

end Coelestis.Response
