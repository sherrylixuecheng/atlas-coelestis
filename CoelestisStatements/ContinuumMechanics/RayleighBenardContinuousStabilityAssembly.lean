import CoelestisStatements.ContinuumMechanics.RayleighBenardActiveStabilityAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousAssembly
import Mathlib.Analysis.ODE.ExistUnique

/-!
# FL-20 · Continuous-horizontal onset and active energy

The common below-threshold longitudinal kinetic and temperature energy
decays under the actual continuous positive-mode multiplier and its
Plancherel evolution. Above the threshold, a positive-measure horizontal
band in the fundamental vertical mode supplies a growing square-
integrable wavepacket. The vertical-constant shear sector has a separate
heat evolution.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal ENNReal Matrix Matrix.Norms.Operator lp Topology Topology

namespace Coelestis.ContinuumMechanics

/-- Larger active characteristic root at the angular horizontal frequency. -/
noncomputable def rayleighContinuousGrowthRate (Pr Ra : ℝ) (q : RayleighContinuousFrequency) : ℝ :=
  let a := rayleighContinuousA q
  let s := rayleighContinuousS q
  (Real.sqrt (((Pr - 1) * a) ^ 2 + 4 * Pr * Ra * s ^ 2) - (Pr + 1) * a) / 2

/-- A real eigenvector in the original normalized active coordinates. -/
noncomputable def rayleighContinuousGrowingVector (Pr Ra : ℝ) (q : RayleighContinuousFrequency) :
    RayleighContinuousFibre :=
  (![Complex.ofReal (rayleighContinuousGrowthRate Pr Ra q + rayleighContinuousA q),
    Complex.ofReal (rayleighContinuousS q)], 0)

/-- A uniform weighted energy bound for the actual continuous active
multiplier, below the free–free onset. -/
theorem rayleigh_continuous_active_multiplier_decay (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    ∃ γ > 0, ∃ c > 0, ∀ (q : RayleighContinuousFrequency), q.1 ≠ 0 →
      ∀ (x : RayleighContinuousFibre) (t : ℝ), 0 ≤ t →
        let u := (rayleighContinuousMultiplier Pr Ra t q x).1
        ‖u 0‖ ^ 2 + γ * ‖u 1‖ ^ 2 ≤ (‖x.1 0‖ ^ 2 + γ * ‖x.1 1‖ ^ 2) * Real.exp (-c * t) := by
  sorry

/-- The actual Plancherel evolution of arbitrary positive-mode data has
uniform exponential decay in the weighted active energy below onset. -/
theorem rayleigh_continuous_active_physical_decay (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : Ra < 27 * Real.pi ^ 4 / 4) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let F := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ γ > 0, ∃ c > 0, ∀ (u₀ : Fin 3 → H),
      ∃ (u : ℝ≥0 → Fin 3 → H), Continuous u ∧ u 0 = u₀ ∧
        (∀ t : ℝ≥0, ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 3),
          F (u t i) η n = rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
              (rayleighPositivePack (fun j => F (u₀ j) η n))) i) ∧
        ∀ t : ℝ≥0, ‖u t 0‖ ^ 2 + γ * ‖u t 1‖ ^ 2 ≤
          (‖u₀ 0‖ ^ 2 + γ * ‖u₀ 1‖ ^ 2) * Real.exp (-c * (t : ℝ)) := by
  sorry

/-- Above the free–free threshold there is a nonzero square-integrable
wavepacket supported in a single fundamental-mode horizontal ball.
The exact forward multiplier evolves it with a strictly positive common
exponential lower rate. Frequencies are angular in this spectral statement. -/
theorem rayleigh_continuous_supercritical_wavepacket (Pr Ra : ℝ) (hPr : 0 < Pr)
    (hRa : 27 * Real.pi ^ 4 / 4 < Ra) :
    let ν := rayleighContinuousSpectralMeasure
    ∃ δ > 0, ∃ (ξ₀ : RayleighHorizontalFrequency) (r : ℝ), 0 < r ∧
      ∃ f : Lp RayleighContinuousFibre 2 ν, f ≠ 0 ∧
        (∀ᵐ q ∂ν, (q.1 ∉ Metric.ball ξ₀ r ∨ q.2 ≠ 0) → f q = 0) ∧
        ∃ U : ℝ≥0 → Lp RayleighContinuousFibre 2 ν, Continuous U ∧ U 0 = f ∧
          (∀ t : ℝ≥0, U t =ᵐ[ν] fun q => rayleighContinuousMultiplier Pr Ra t q (f q)) ∧
          ∀ t : ℝ≥0, Real.exp (δ * (t : ℝ)) * ‖f‖ ≤ ‖U t‖ := by
  sorry

end Coelestis.ContinuumMechanics
