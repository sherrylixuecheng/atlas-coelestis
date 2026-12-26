import CoelestisStatements.AMOPhysics.KramersHeisenberg

import Mathlib.Tactic

/-!
# AM-22 · Second-order scattering amplitude on resonance

`tendsto_secondOrderAmplitude_kramersHeisenberg` divides the second-order amplitude by `t` and
assumes that no intermediate state is resonant. On the energy shell and without that assumption the
amplitude divided by `t²` tends to `−R/2`, where `R` is the sum of the dipole products over the
resonant intermediate states. If `R ≠ 0` the amplitude divided by `t` has no limit. A two-level
atom with unit gap, `ω = ω' = 1` and off-diagonal dipole has `R = 1`.

Setting: finite atomic basis, one photon in and one photon out, `ħ = 1`, sharp levels.
Not covered: linewidths, wave packets, higher orders of the Dyson series.

Proof sketch: the time-ordered kernel with gap `b` is `−t²/2` for `b = 0` and is bounded by
`(2/|b|) t` for `b ≠ 0`.

Catalogue id: AM-22. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open Matrix Filter Topology

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum of the dipole products over the resonant intermediate atomic states. -/
noncomputable def khResonantWeight (e : ι → ℝ) (D D' : Matrix ι ι ℂ) (i f : ι) (ω ω' : ℝ) : ℂ :=
  ∑ n, ((if e i + ω = e n then D' f n * D n i else 0) +
    (if e i - ω' = e n then D f n * D' n i else 0))

/-- On the energy shell the second-order amplitude grows as `−(R/2) t²`, with `R` the resonant
dipole weight. No nonresonance condition is assumed. -/
theorem tendsto_secondOrderAmplitude_div_sq (e : ι → ℝ) (D D' : Matrix ι ι ℂ)
    (i f : ι) (ω ω' : ℝ) (hEnergy : ω' = ω + e i - e f) :
    Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
          (f, false, true) (i, true, false) / (t : ℂ) ^ 2) atTop
      (𝓝 (-(1 / 2) * khResonantWeight e D D' i f ω ω')) := by
  sorry

/-- With nonzero resonant weight the amplitude divided by `t` has no limit. -/
theorem secondOrderAmplitude_div_not_tendsto (e : ι → ℝ) (D D' : Matrix ι ι ℂ)
    (i f : ι) (ω ω' : ℝ) (hEnergy : ω' = ω + e i - e f)
    (hWeight : khResonantWeight e D D' i f ω ω' ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm (khInteraction e D D' ω ω') 2 t
          (f, false, true) (i, true, false) / (t : ℂ)) atTop (𝓝 L) := by
  sorry

/-- Counterexample to dropping the nonresonance condition: a two-level atom of unit gap driven at
its transition frequency. -/
theorem kramersHeisenberg_resonant_two_level :
    ¬ ∃ L : ℂ, Tendsto (fun t : ℝ =>
        QuantumDynamics.dysonOrderedTerm
          (khInteraction (![0, 1] : Fin 2 → ℝ) !![0, 1; 1, 0] !![0, 1; 1, 0] 1 1) 2 t
          ((0 : Fin 2), false, true) ((0 : Fin 2), true, false) / (t : ℂ)) atTop (𝓝 L) := by
  sorry

end Coelestis.AMOPhysics
