import CoelestisStatements.MaterialsResponse.ShockleyQueisserTwoSidedDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# MR-15 · Interior optimal band gap in the full-Planck detailed-balance model

Theory: Shockley–Queisser detailed balance (J. Appl. Phys. 32 (1961) 510). The efficiency of a
single-junction cell, as a function of band gap with the voltage chosen optimally, attains its
maximum at a strictly positive band gap, where the band-gap balance condition holds.

Setting and assumptions (each an explicit hypothesis):
* radiative limit, step absorptance at the gap `g`, ideal-diode current
  `gain · N(source, g) − emission · N(cell, g) · (e^v − 1)` with `v` in thermal-voltage units and
  `N(T, g) = ∫_{e > g} e² / (e^{e/T} − 1) de` the full Planck photon-number tail
  (no spectral cutoff); efficiency `sqPower … g v / incident`;
* positive source and cell temperatures, positive generation and emission prefactors and
  positive incident power (`hSource`, `hCell`, `hGain`, `hEmission`, `hIncident`);
* a zero-gap condition (`hZeroGapBeaten`, or `hHotSource` in the explicit form): with
  `a = gain·source/(emission·cell)`, `(1 + a)(1 + log(1 + a))` lies below `1 + G₀/D₀`, where
  `G₀/D₀` is the zero-gap generation-to-dark ratio. By the `T³` scaling of the photon number
  (`sqPhotonTail_zero_scaling`) this ratio equals `a · (source/cell)²`. The condition says the
  optimal zero-gap voltage `v₀` obeys `e^{v₀} − 1 > a`, so that opening a small gap raises the
  power. It fails at equal temperatures (see the test file), where the maximum sits at zero gap.

Version: joint maximization of the efficiency over all gaps `b ≥ 0` and voltages `u ≥ 0`
(unbounded ranges). The headline gives a maximizer `(g, v)` with `g > 0`, the voltage
stationarity `(1 + v)e^v = 1 + G(g)/D(g)`, the band-gap balance
`gain · n(source, g) = emission · n(cell, g) · (e^v − 1)` between the spectral densities at the
gap, and positive efficiency. Because the maximum is joint, `g` also maximizes the
optimal-voltage efficiency `b ↦ sup_u η(b, u)`.

Headline for MR-15's chosen version (`sq_global_efficiency_maximum_characterization`) needs no
zero-gap condition: the joint maximum exists, obeys the voltage stationarity, and either sits at
zero gap with `e^v − 1 ≤ a` (non-positive right gap derivative) or at a positive gap obeying the
band-gap balance. The zero-gap condition is the sharp first-order criterion that rules out the
first branch; it is a property of the parameters (it fails at equal temperatures), so it cannot
be derived from positivity alone and stays an explicit hypothesis of the interior-gap corollaries.

Proof sketch: the global maximum exists (`sq_global_power_maximum`). If its gap were zero, the
bounds `T e e^{−e/T} ≤ n(T, e) ≤ T e` and the zero-gap condition make the gap derivative of the
power at fixed `v₀` positive on an interval `(0, cell · log K)`; the mean value theorem then gives
a positive-gap competitor, a contradiction. At the interior maximizer Fermat's theorem with the
two-sided gap derivative gives the balance condition.

Not covered: the numerical optimal gap (about 1.3 eV) and limiting efficiency (about one third)
for the solar spectrum; uniqueness of the maximizer; a derivation of the prefactors `gain`,
`emission` from geometry; nonradiative recombination; a proof that the physical solar parameters
satisfy the zero-gap condition (they do numerically: `a ≈ 4.4·10⁻⁴`, `(source/cell)² = 400`).

Catalogue id: MR-15. Written by Claude Opus 5.5 medium, on the drafts of GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

/-- Photon-number `T³` law: the full Planck photon tail from zero scales as the cube of
the temperature. -/
theorem sqPhotonTail_zero_scaling (T : ℝ) (hT : 0 < T) :
    sqPhotonTail T 0 = T ^ 3 * sqPhotonTail 1 0 := by
  sorry

/-- **Interior optimal band gap.** Under the zero-gap condition the global maximizer of the
full-Planck detailed-balance efficiency over all gaps and voltages has a strictly positive gap,
at which the voltage stationarity and the band-gap balance conditions hold. -/
theorem sq_global_efficiency_maximum_interior_gap (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident)
    (hZeroGapBeaten :
      (1 + gain * source / (emission * cell)) *
          (1 + Real.log (1 + gain * source / (emission * cell))) <
        1 + gain * sqPhotonTail source 0 / (emission * sqPhotonTail cell 0)) :
    ∃ g v : ℝ, 0 < g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      gain * planckPhotonSpectrum source g =
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1) ∧
      0 < sqPower source cell gain emission g v / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident := by
  sorry

/-- **Interior optimal band gap, explicit form.** With `a = gain·source/(emission·cell)`, the
condition `(1 + a)(1 + log(1 + a)) < 1 + a·(source/cell)²` on the temperatures and prefactors
alone puts the global efficiency maximizer at a positive band gap obeying the voltage
stationarity and band-gap balance conditions. -/
theorem sq_global_efficiency_maximum_interior_gap_of_temperatures
    (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident)
    (hHotSource :
      (1 + gain * source / (emission * cell)) *
          (1 + Real.log (1 + gain * source / (emission * cell))) <
        1 + gain * source / (emission * cell) * (source / cell) ^ 2) :
    ∃ g v : ℝ, 0 < g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      gain * planckPhotonSpectrum source g =
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1) ∧
      0 < sqPower source cell gain emission g v / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident := by
  sorry

/-- **Characterization of the detailed-balance optimum (MR-15).** With no condition beyond
positivity of the temperatures, prefactors and incident power, the full-Planck efficiency attains
a joint maximum over all gaps `b ≥ 0` and voltages `u ≥ 0`. At the maximizer `(g, v)` the voltage
stationarity holds and the efficiency is positive, and exactly one of two first-order conditions
in the gap holds: either the gap is zero and `e^v − 1 ≤ gain·source/(emission·cell)` (the
right-hand gap derivative at zero is not positive), or the gap is positive and the band-gap balance
`gain · n(source, g) = emission · n(cell, g) · (e^v − 1)` holds. -/
theorem sq_global_efficiency_maximum_characterization (source cell gain emission incident : ℝ)
    (hSource : 0 < source) (hCell : 0 < cell) (hGain : 0 < gain) (hEmission : 0 < emission)
    (hIncident : 0 < incident) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      0 < sqPower source cell gain emission g v / incident ∧
      (∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident) ∧
      ((g = 0 ∧ Real.exp v - 1 ≤ gain * source / (emission * cell)) ∨
        (0 < g ∧ gain * planckPhotonSpectrum source g =
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) := by
  sorry

end Coelestis.MaterialsResponse
