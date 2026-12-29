import CoelestisStatements.CriticalPhenomena.BerlinKacCriticalBeta

/-!
# CP-19 · Berlin–Kac spherical model: the exact free energy in every dimension, and a phase transition iff `d > 2`

**Theory.** The Berlin–Kac spherical model on the periodic hypercube `(ℤ/(L+1))^d`, in the
conventions of `BerlinKacHighTemperature` (CP-58) and `BerlinKacCriticalBeta` (CP-59): continuum
symbol `g(x) = ∑ⱼ (1 - cos (2π xⱼ))` on the unit cube `[0,1)^d`, limiting action
`F_β(u) = β u - ∫ log (u + g)`, variational free energy `ψ_d(β) = inf_{u ≥ 0} F_β(u)`
(`berlinKacVariationalFreeEnergy`) and critical inverse temperature `β_c = ∫ g⁻¹`.
This module removes the restriction `d ≥ 3` from the exact free-energy formula and assembles
the two halves of "phase transition iff `d > 2`" into single equivalences.

We prove, for every dimension `d ≥ 1`:

* `berlinKac_cube_gap_pos_ae_of_one_le`, `berlinKac_cube_integrable_log_gap_of_one_le`:
  `g > 0` almost everywhere and `log g` is integrable on the cube (CP-59.18/CP-59.21 had
  `d ≥ 3`, through `∫ g⁻¹ < ∞`; here the bound `g(x) ≥ 1 - cos (2π x₀)` reduces it to the
  one-dimensional integrability of `log (1 - cos (2π t))`, which holds because `1 - cos (2π t)`
  is analytic and not identically zero);
* `berlinKac_variationalFreeEnergy_eq_root_of_one_le`: if `m* > 0` solves `∫ (m* + g)⁻¹ = β`,
  the infimum `ψ_d(β)` is attained at `m*` (CP-59.23 without `d ≥ 3`);
* `berlinKac_torus_freeEnergy_limit_formula`: **the exact Berlin–Kac free energy.** For every
  `β > 0` the per-site hard-sphere log-partition function on the torus converges to
  `ψ_d(β)/2 + log (2π/β)/2`;
* `berlinKac_torus_nn_freeEnergy_limit_formula`: the same for the real-space nearest-neighbour
  coupling `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}`: limit `β d + ψ_d(2β)/2 + log (2π/(2β))/2`;
* `berlinKac_variationalFreeEnergy_analyticAt_lowDim`: `ψ_d` is real-analytic on `(0, ∞)` for
  `d = 1, 2`;
* `berlinKac_physicalFreeEnergy_analytic_iff`, `berlinKac_freeEnergy_analytic_iff`,
  `berlinKac_nn_physicalFreeEnergy_analytic_iff`: **phase transition iff `d > 2`.** The
  thermodynamic free energy (any function that is the limit at every `β > 0`; for the
  Fourier-diagonal model, the explicit formula; for the real-space model, any limit function)
  is real-analytic at every `β > 0` if and only if `d ≤ 2`.

**Assumptions.** `d ≥ 1`, `β > 0`; the limits are taken along the tori `(ℤ/(L+1))^d`,
`L → ∞`, with the hard constraint on the unit sphere and Mathlib's surface measure
(normalization `(N/2) log N`, CP-55). Lean's `Real.log 0 = 0` is used only on the null set
`{g = 0}`.

**Proof sketch.** On the cube minus the null hyperplane `{x₀ = 0}` (`Measure.ae_eval_ne` for
the product measure), `0 < 1 - cos (2π x₀) ≤ g(x) ≤ 2d`, so `|log g| ≤ 2d + |log (1 - cos (2π x₀))|`,
and the right side is integrable by `MeromorphicOn.intervalIntegrable_log` and
`integrable_comp_eval`. The root minimizes `F_β` by the integrated tangent inequality of CP-56
exactly as in CP-59.23. For `d ≤ 2` the formula follows from CP-59.8 and the root identity; for
`d ≥ 3` it is CP-59.38. The equivalences combine CP-59.42 (`d ≤ 2`, analytic) with CP-59.39
(`d ≥ 3`, not analytic at `β_c`) and uniqueness of limits; the real-space version uses the
identity `Z_NN(β) = exp (N β d) Z(2β)` of CP-59.40.

**Not covered.** Exhaustions of `ℤ^d` other than the periodic tori (free or fixed boundary
boxes); the order of the transition, critical exponents and the spontaneous magnetisation.

Catalogue: CP-19 (exact free energy on `ℤ^d`, phase transition iff `d > 2`).
-/

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

section LogGap

variable (d : ℕ)

/-- For `d ≥ 1` the symbol is positive almost everywhere on the cube. -/
theorem berlinKac_cube_gap_pos_ae_of_one_le (hd : 1 ≤ d) :
    ∀ᵐ x ∂volume.restrict (bkCube d), 0 < bkCubeGap x := by
  sorry

/-- **`log g` is integrable on the cube in every dimension `d ≥ 1`.** -/
theorem berlinKac_cube_integrable_log_gap_of_one_le (hd : 1 ≤ d) :
    IntegrableOn (fun x : Fin d → ℝ => Real.log (bkCubeGap x)) (bkCube d) := by
  sorry

end LogGap

section RootMin

variable (d : ℕ)

/-- **The infimum is attained at the spherical root, in every dimension `d ≥ 1`.** If `m* > 0`
solves `∫ (m* + g)⁻¹ = β`, then `ψ_d(β) = F_β(m*)`. -/
theorem berlinKac_variationalFreeEnergy_eq_root_of_one_le (hd : 1 ≤ d) {β ms : ℝ}
    (hms : 0 < ms) (hI : ∫ x in bkCube d, (ms + bkCubeGap x)⁻¹ = β) :
    berlinKacVariationalFreeEnergy d β =
      berlinKacLimitAction (volume.restrict (bkCube d)) bkCubeGap β ms := by
  sorry

end RootMin

section Formula

variable (d : ℕ)

/-- **CP-19, the exact Berlin–Kac free energy in every dimension.** For `d ≥ 1` and every
`β > 0`, the per-site hard-sphere log-partition function on the periodic hypercube converges to
`ψ_d(β)/2 + log (2π/β)/2`, with `ψ_d(β) = inf_{u ≥ 0} (β u - ∫_{[0,1)^d} log (u + g))`. -/
theorem berlinKac_torus_freeEnergy_limit_formula (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy d β / 2 + Real.log (2 * π / β) / 2)) := by
  sorry

/-- **CP-19, real-space nearest-neighbour free energy in every dimension.** For `d ≥ 1` and
`β > 0`, the per-site log-partition function of the real-space model with coupling
`β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` on the torus converges to `β d + ψ_d(2β)/2 + log (2π/(2β))/2`. -/
theorem berlinKac_torus_nn_freeEnergy_limit_formula (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℕ =>
        (Real.log (berlinKacTorusNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (β * d + (berlinKacVariationalFreeEnergy d (2 * β) / 2 +
        Real.log (2 * π / (2 * β)) / 2))) := by
  sorry

end Formula

section Analytic

variable (d : ℕ)

/-- **CP-19, `ψ_d` is real-analytic for `d = 1, 2`.** -/
theorem berlinKac_variationalFreeEnergy_analyticAt_lowDim (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {β : ℝ}
    (hβ : 0 < β) : AnalyticAt ℝ (berlinKacVariationalFreeEnergy d) β := by
  sorry

/-- **CP-19, phase transition iff `d > 2` (physical free energy).** Let `d ≥ 1` and let `F β`
be the thermodynamic limit of the per-site hard-sphere log-partition function on the torus for
every `β > 0`. Then `F` is real-analytic at every `β > 0` if and only if `d ≤ 2`; for `d ≥ 3` it
fails at `β_c`. -/
theorem berlinKac_physicalFreeEnergy_analytic_iff (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin d → Fin (L + 1) => -(β * berlinKacTorusGap d L k))) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ F β) ↔ d ≤ 2 := by
  sorry

/-- **CP-19, phase transition iff `d > 2` (explicit formula).** For `d ≥ 1` the Berlin–Kac
free energy `β ↦ ψ_d(β)/2 + log (2π/β)/2` (the thermodynamic limit at every `β > 0`) is
real-analytic at every `β > 0` if and only if `d ≤ 2`. -/
theorem berlinKac_freeEnergy_analytic_iff (hd : 1 ≤ d) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ
      (fun b => berlinKacVariationalFreeEnergy d b / 2 + Real.log (2 * π / b) / 2) β) ↔
      d ≤ 2 := by
  sorry

/-- **CP-19, phase transition iff `d > 2` (real-space nearest-neighbour model).** Let `d ≥ 1`
and let `F β` be the thermodynamic limit of the per-site log-partition function of the
real-space model `β ∑ₓ ∑ⱼ sₓ s_{x+eⱼ}` on the torus for every `β > 0`. Then `F` is
real-analytic at every `β > 0` if and only if `d ≤ 2`. -/
theorem berlinKac_nn_physicalFreeEnergy_analytic_iff (hd : 1 ≤ d) (F : ℝ → ℝ)
    (hF : ∀ β : ℝ, 0 < β → Tendsto (fun L : ℕ =>
        (Real.log (berlinKacTorusNNPartition d L β) +
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin d → Fin (L + 1)))) /
          (Fintype.card (Fin d → Fin (L + 1)) : ℝ)) atTop (𝓝 (F β))) :
    (∀ β : ℝ, 0 < β → AnalyticAt ℝ F β) ↔ d ≤ 2 := by
  sorry

end Analytic

end Coelestis.CriticalPhenomena
