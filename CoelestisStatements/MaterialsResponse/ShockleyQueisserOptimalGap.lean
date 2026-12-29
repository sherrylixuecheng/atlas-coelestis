import CoelestisStatements.MaterialsResponse.ShockleyQueisserInteriorGap

/-!
# MR-15 · Optimal band gap of the detailed-balance curve: envelope theorem and first-order condition

Theory: Shockley–Queisser detailed balance (J. Appl. Phys. 32 (1961) 510,
doi 10.1063/1.1736034). For each band gap the cell is operated at its maximum-power voltage; the
resulting optimal-voltage efficiency `η*(E_g)` is the Shockley–Queisser curve. This module
characterizes the optimal band gap on that curve.

Setting and assumptions (each an explicit hypothesis, the same model as
`ShockleyQueisserInteriorGap`):
* radiative limit, step absorptance at the gap `b`, ideal-diode current
  `gain · N(source, b) − emission · N(cell, b) · (e^u − 1)` with `u` in thermal-voltage units,
  `N(T, b) = ∫_{e > b} e² / (e^{e/T} − 1) de` the full Planck photon-number tail (no spectral
  cutoff) and `n(T, b) = b² / (e^{b/T} − 1)` its spectral density at the gap;
* the source (solar) temperature `source`, the cell temperature `cell`, the prefactors `gain`,
  `emission` and the incident power `incident` are free positive parameters;
* `sqOptimalPower b = sup_{u ≥ 0} P(b, u)` is the optimal-voltage power at gap `b`.

Results.
* `sqOptimalPower_hasDerivAt_gap` (envelope theorem): at every positive gap `g` with
  maximum-power voltage `v` (the root of `(1 + v)e^v = 1 + G/D`), `sqOptimalPower g = P(g, v)` and
  `d sqOptimalPower / dg = v · (−gain · n(source, g) + emission · n(cell, g) · (e^v − 1))`, the
  partial gap derivative at fixed voltage. The voltage term drops out because `∂_u P = 0` at `v`.
* `sq_optimal_efficiency_gap_first_order`: at any positive gap maximizing `η* = sqOptimalPower /
  incident`, the derivative of `η*` vanishes and the band-gap balance
  `gain · n(source, g) = emission · n(cell, g) · (e^v − 1)` holds at the optimal voltage.
* `sq_optimal_gap_characterization`: the curve `η*` attains its maximum over all gaps `b ≥ 0`;
  at a maximizer `g` (with its optimal voltage `v`) either `g = 0` and
  `e^v − 1 ≤ gain·source/(emission·cell)`, or `g > 0`, `η*'(g) = 0` and the band-gap balance holds.
* `sq_gap_balance_unique`: for `source ≠ cell` and a fixed positive voltage, the band-gap balance
  has at most one positive solution, so at fixed voltage the gap derivative of the power vanishes
  at most once on `(0, ∞)`.
* `sq_optimal_gap_unique_of_transversal` (round 2): with the gap discriminant
  `ψ(b) = 1 + G(b)/D(b) − (1 + ρ(b))(1 + log(1 + ρ(b)))`, `ρ = gain·n(source, b)/(emission·n(cell, b))`
  (`sqGapDiscriminant`, built from photon tails and densities only), the slope of `η*` at a positive
  gap has the sign of `ψ`. If `ψ` has a negative derivative at each of its positive zeros
  (transversality, an explicit hypothesis), the curve `η*` has exactly one maximizer on `[0, ∞)`.
* `sq_optimal_gap_unique_equal_temperatures`: for `source = cell`, `ψ < 0` on `(0, ∞)`, so
  transversality holds vacuously and zero gap is the unique, strict maximizer.

Uniqueness for the general class. Whether the maximizer is unique for every positive
`(source, cell, gain, emission)` is not decided here. A numerical scan (report, round 2) found
no parameter set with two local maxima of `η*` and no non-transversal zero of `ψ`, so no
counterexample is offered; the general statement stays owed, and transversality is the explicit
extra hypothesis. Uniqueness proof: a positive maximizer is a zero of `ψ` (first-order condition);
transversality makes `ψ` positive to the left of any positive zero (closed-set supremum argument
plus the intermediate value theorem), so two positive zeros are impossible, and a zero-gap maximizer
next to a positive one is ruled out because `η*` is strictly increasing on `(0, g]` and the zero-gap
power is a right limit of fixed-voltage powers.

Proof sketch. Envelope: `P(b, v) − P(g, v) ≤ η*(b) − η*(g) ≤ P(b, u_b) − P(g, u_b)` with `u_b`
the optimal voltage at `b`; `u_b → v` because the stationarity map `(1 + u)e^u` is strictly
increasing and its right-hand side `1 + G(b)/D(b)` is continuous; both difference quotients tend
to the partial derivative. Uniqueness: the balance is
`h(b) = gain(e^{b/cell} − 1) − emission(e^v − 1)(e^{b/source} − 1) = 0`; `h(0) = 0` and `h'`
has at most one zero, so Rolle's theorem rules out two positive zeros.

Not covered: uniqueness of the maximizer of `η*` without the transversality hypothesis (for
`source ≠ cell`); the numerical optimum (about 1.3 eV, about one third) for the solar spectrum; a geometric derivation
of the prefactors; nonradiative recombination.

Catalogue id: MR-15 (proposals MR-15.5–MR-15.8 in `catalog-draft.toml`). Statement and proof
written by Claude Opus 5.5 medium; imports the MR-15 modules without changing them.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

/-- Optimal-voltage detailed-balance power at band gap `b`: `sup_{u ≥ 0} P(b, u)`. -/
noncomputable def sqOptimalPower (source cell gain emission b : ℝ) : ℝ :=
  sSup ((fun u => sqPower source cell gain emission b u) '' Ici 0)

/-- **Envelope theorem for the band gap (MR-15).** At a positive gap `g` whose maximum-power
voltage is `v`, the optimal-voltage power equals `P(g, v)` and its gap derivative equals the
fixed-voltage partial derivative `v · (−gain · n(source, g) + emission · n(cell, g) · (e^v − 1))`. -/
theorem sqOptimalPower_hasDerivAt_gap (source cell gain emission g v : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hGap : 0 < g) (hVoltage : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g)) :
    sqOptimalPower source cell gain emission g = sqPower source cell gain emission g v ∧
      HasDerivAt (sqOptimalPower source cell gain emission)
        (v * (-gain * planckPhotonSpectrum source g +
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) g := by
  sorry

/-- **First-order condition at an optimal band gap.** If a positive gap `g`, with maximum-power
voltage `v`, maximizes the optimal-voltage efficiency over all gaps `b ≥ 0`, then that
efficiency has derivative zero at `g` and the band-gap balance holds at `v`. -/
theorem sq_optimal_efficiency_gap_first_order (source cell gain emission incident g v : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident) (hGap : 0 < g) (hVoltage : 0 ≤ v)
    (hStat : (1 + v) * Real.exp v =
      1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g))
    (hMax : ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower source cell gain emission b / incident ≤
        sqOptimalPower source cell gain emission g / incident) :
    HasDerivAt (fun b => sqOptimalPower source cell gain emission b / incident) 0 g ∧
      gain * planckPhotonSpectrum source g =
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1) := by
  sorry

/-- **Characterization of the optimal band gap (MR-15).** For positive temperatures, prefactors
and incident power, the optimal-voltage efficiency `b ↦ sqOptimalPower b / incident` attains its
maximum over all gaps `b ≥ 0`. At a maximizer `g`, with maximum-power voltage `v`, the efficiency
equals the joint optimum `P(g, v)/incident`, and either `g = 0` with
`e^v − 1 ≤ gain·source/(emission·cell)`, or `g > 0`, the efficiency has derivative zero at `g`
(envelope theorem) and the band-gap balance `gain · n(source, g) = emission · n(cell, g) · (e^v − 1)`
holds. -/
theorem sq_optimal_gap_characterization (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      sqOptimalPower source cell gain emission g = sqPower source cell gain emission g v ∧
      (∀ b : ℝ, 0 ≤ b →
        sqOptimalPower source cell gain emission b / incident ≤
          sqOptimalPower source cell gain emission g / incident) ∧
      ((g = 0 ∧ Real.exp v - 1 ≤ gain * source / (emission * cell)) ∨
        (0 < g ∧
          HasDerivAt (fun b => sqOptimalPower source cell gain emission b / incident) 0 g ∧
          gain * planckPhotonSpectrum source g =
            emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) := by
  sorry

/-- **Uniqueness of the band-gap balance at fixed voltage (MR-15).** For distinct source and
cell temperatures and a fixed positive voltage `v`, at most one positive gap satisfies the
band-gap balance `gain · n(source, b) = emission · n(cell, b) · (e^v − 1)`. -/
theorem sq_gap_balance_unique (source cell gain emission v g₁ g₂ : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hTemperatures : source ≠ cell) (hVoltage : 0 < v) (hGap₁ : 0 < g₁) (hGap₂ : 0 < g₂)
    (hBalance₁ : gain * planckPhotonSpectrum source g₁ =
      emission * planckPhotonSpectrum cell g₁ * (Real.exp v - 1))
    (hBalance₂ : gain * planckPhotonSpectrum source g₂ =
      emission * planckPhotonSpectrum cell g₂ * (Real.exp v - 1)) :
    g₁ = g₂ := by
  sorry


/-! ## Uniqueness of the optimal band gap (round 2)

Sign of the curve's slope. With `Q = G/D` the generation-to-dark ratio, `ρ = gain·n(source, b) /
(emission·n(cell, b))` the spectral ratio at the gap and `F(y) = (1 + y)(1 + log(1 + y))`, the
discriminant `ψ = 1 + Q − F(ρ)` equals `F(w) − F(ρ)` with `w = e^v − 1`, `v` the maximum-power
voltage, while the envelope slope is `v · emission · n(cell, b) · (w − ρ)`. As `F` is strictly
increasing, the slope of `η*` has the sign of `ψ`. -/

/-- Spectral ratio `gain · n(source, b) / (emission · n(cell, b))` at the gap. -/
noncomputable def sqSpectralRatio (source cell gain emission b : ℝ) : ℝ :=
  gain * planckPhotonSpectrum source b / (emission * planckPhotonSpectrum cell b)

/-- Gap discriminant `ψ(b) = 1 + G(b)/D(b) − (1 + ρ(b))(1 + log(1 + ρ(b)))`: at a positive gap
the slope of the Shockley–Queisser curve has the sign of `ψ(b)`. Built from the photon tails and
spectral densities only; the maximum-power voltage does not enter. -/
noncomputable def sqGapDiscriminant (source cell gain emission b : ℝ) : ℝ :=
  1 + gain * sqPhotonTail source b / (emission * sqPhotonTail cell b) -
    (1 + sqSpectralRatio source cell gain emission b) *
      (1 + Real.log (1 + sqSpectralRatio source cell gain emission b))

/-- **Uniqueness of the optimal band gap under transversality (MR-15).** Suppose that at every
positive zero of the gap discriminant `ψ` (`sqGapDiscriminant`, built from the photon tails and
spectral densities alone) `ψ` has a negative derivative. Then the Shockley–Queisser curve
`b ↦ sqOptimalPower b / incident` has exactly one maximizer on `[0, ∞)`. -/
theorem sq_optimal_gap_unique_of_transversal (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident)
    (hTransversal : ∀ b : ℝ, 0 < b → sqGapDiscriminant source cell gain emission b = 0 →
      ∃ d : ℝ, d < 0 ∧ HasDerivAt (sqGapDiscriminant source cell gain emission) d b) :
    ∃! g : ℝ, 0 ≤ g ∧ ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower source cell gain emission b / incident ≤
        sqOptimalPower source cell gain emission g / incident := by
  sorry

/-- **Equal temperatures: the optimal gap is zero and unique.** When the source and the cell have the
same temperature, `ψ(b) = −(1 + gain/emission) log(1 + gain/emission) < 0` at every positive gap,
so transversality holds vacuously, and every positive gap is strictly worse than zero gap. -/
theorem sq_optimal_gap_unique_equal_temperatures (T gain emission incident : ℝ)
    (hT : 0 < T) (hGain : 0 < gain) (hEmission : 0 < emission) (hIncident : 0 < incident) :
    (∃! g : ℝ, 0 ≤ g ∧ ∀ b : ℝ, 0 ≤ b →
      sqOptimalPower T T gain emission b / incident ≤
        sqOptimalPower T T gain emission g / incident) ∧
      ∀ b : ℝ, 0 < b →
        sqOptimalPower T T gain emission b / incident < sqOptimalPower T T gain emission 0 / incident := by
  sorry

end Coelestis.MaterialsResponse
