import CoelestisStatements.RateTheory.RRKM
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# RT-07 · The RRKM rate formula from the microcanonical transition-state flux (statement)

**What changes against RT-07.** In `RateTheory.RRKM` the RRKM formula
`k(E) = N‡(E − E₀)/(h ρ(E))` is the definition `rrkmRate`. Here it is derived as
microcanonical transition-state theory (TST): the rate is the one-way flux of systems at energy
`E` through the dividing surface, divided by the density of reactant states at `E`.

**Setting.** At the dividing surface the reaction coordinate is a classical degree of freedom
with mass `m > 0`, momentum `p` and phase-space cell `h > 0`, and its kinetic energy is `p²/(2m)`.
The remaining transition-state degrees of freedom enter through their sum of states `N‡(ε)`: the
number of transition-state states with energy at most `ε` above the threshold `E₀`. It may be
quantum (a step function) or classical. The explicit assumptions on `N‡` are:
* it is monotone;
* it vanishes at negative energies.

A system with transition-state energy `ε` and momentum `p` has total energy `E₀ + ε + p²/(2m)`.
It crosses forward at the rate `p/m` per unit length of the reaction coordinate, and the
phase-space measure of the coordinate pair is `dq dp/h`. So the one-way flux of the systems with
total energy at most `E` is
`Φ(E) = (1/h) ∫_{p>0} (p/m) N‡(E − E₀ − p²/(2m)) dp` (`tstCumulativeFlux`). Its energy
derivative `dΦ/dE` is the flux at energy `E`. The microcanonical TST rate is that flux divided by
the reactant density of states `ρ(E)` (`tstMicrocanonicalRate`).

**Model inputs (not derived).** The flux-over-population form is the content of the
statistical assumptions: the reactant is microcanonically equilibrated at every energy (rapid
intramolecular energy redistribution), the dividing surface is not recrossed, and the reaction
coordinate is classical (no tunnelling). The reactant density of states is an input function.

**Results.**
* `tst_momentum_substitution`: `∫_{p>0} (p/m) g(p²/(2m)) dp = ∫_{u>0} g(u) du` for every `g`.
* `tstCumulativeFlux_eq`: `Φ(E) = (1/h) ∫_0^{E−E₀} N‡(ε) dε`.
* `tstCumulativeFlux_hasDerivAt`: at an energy where `N‡` is continuous at `E − E₀` (no
  transition-state level exactly at `E − E₀`), the flux at energy `E` is `N‡(E − E₀)/h`.
* `tstMicrocanonicalRate_eq_rrkmRate`: so the microcanonical TST rate is the RRKM formula
  `rrkmRate N‡ ρ h E₀ E`, including the convention `k = 0` at and below threshold.
* `tstMicrocanonicalRate_classical_eq_kassel`: with the classical harmonic counts of RT-07
  (`n ≥ 1` transition-state oscillators, the count taken as `0` below zero energy), the
  microcanonical TST rate equals the Kassel rate `ν̄ (1 − E₀/E)ⁿ` at every energy.

**Proof sketch.** On `p > 0` the map `p ↦ p²/(2m)` is injective with derivative `p/m`, and the
one-dimensional change of variables gives the substitution. Since `N‡` vanishes for negative
arguments, the integral over `u > 0` is `∫_0^{E−E₀} N‡`. The fundamental theorem of calculus at
a continuity point (monotone functions are locally integrable) gives `dΦ/dE`. At and below
threshold `N‡(E − E₀) = 0`; at `E = E₀` this follows from continuity.

**Not covered.** The dynamical justification of microcanonical equilibrium and of no recrossing.
The classical harmonic count `N(ε) = εⁿ/(n! Π hνᵢ)` is taken from RT-07; its derivation as a
phase-space volume is not given here. Also not covered: tunnelling, angular-momentum
conservation and reaction-path degeneracy.

Catalogue id: RT-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology

/-- Cumulative one-way flux through the dividing surface of the systems with total energy at
most `E`: `(1/h) ∫_{p>0} (p/m) N‡(E − E₀ − p²/(2m)) dp`. -/
noncomputable def tstCumulativeFlux (m h E₀ : ℝ) (Nts : ℝ → ℝ) (E : ℝ) : ℝ :=
  (1 / h) * ∫ p in Ioi (0 : ℝ), p / m * Nts (E - E₀ - p ^ 2 / (2 * m))

/-- Microcanonical TST rate: the flux at energy `E` (energy derivative of the cumulative flux)
divided by the reactant density of states `ρ(E)`. -/
noncomputable def tstMicrocanonicalRate (m h E₀ : ℝ) (Nts ρ : ℝ → ℝ) (E : ℝ) : ℝ :=
  deriv (tstCumulativeFlux m h E₀ Nts) E / ρ E

/-- **Kinetic-energy substitution.** For `m > 0` and every `g`,
`∫_{p>0} (p/m) g(p²/(2m)) dp = ∫_{u>0} g(u) du`. -/
theorem tst_momentum_substitution (m : ℝ) (hm : 0 < m) (g : ℝ → ℝ) :
    ∫ p in Ioi (0 : ℝ), p / m * g (p ^ 2 / (2 * m)) = ∫ u in Ioi (0 : ℝ), g u := by
  sorry

/-- **Cumulative flux.** For `m > 0` and a count `N‡` vanishing at negative energies,
`Φ(E) = (1/h) ∫_0^{E−E₀} N‡(ε) dε`. -/
theorem tstCumulativeFlux_eq (m h E₀ : ℝ) (hm : 0 < m) (Nts : ℝ → ℝ)
    (hzero : ∀ x, x < 0 → Nts x = 0) (E : ℝ) :
    tstCumulativeFlux m h E₀ Nts E = (1 / h) * ∫ x in (0 : ℝ)..(E - E₀), Nts x := by
  sorry

/-- **Flux at energy `E`.** For `m > 0` and a monotone count `N‡` vanishing at negative
energies and continuous at `E − E₀`, the cumulative flux has derivative `N‡(E − E₀)/h` at `E`. -/
theorem tstCumulativeFlux_hasDerivAt (m h E₀ : ℝ) (hm : 0 < m) (Nts : ℝ → ℝ)
    (hmono : Monotone Nts) (hzero : ∀ x, x < 0 → Nts x = 0) (E : ℝ)
    (hcont : ContinuousAt Nts (E - E₀)) :
    HasDerivAt (tstCumulativeFlux m h E₀ Nts) (Nts (E - E₀) / h) E := by
  sorry

/-- **The RRKM formula from microcanonical TST.** For `m > 0` and a monotone transition-state
count `N‡` that vanishes at negative energies and is continuous at `E − E₀`, the microcanonical
TST rate (flux at energy `E` over the reactant density of states) is the RRKM rate
`N‡(E − E₀)/(h ρ(E))`, and `0` at and below threshold. -/
theorem tstMicrocanonicalRate_eq_rrkmRate (m h E₀ : ℝ) (hm : 0 < m) (Nts ρ : ℝ → ℝ)
    (hmono : Monotone Nts) (hzero : ∀ x, x < 0 → Nts x = 0) (E : ℝ)
    (hcont : ContinuousAt Nts (E - E₀)) :
    tstMicrocanonicalRate m h E₀ Nts ρ E = rrkmRate Nts ρ h E₀ E := by
  sorry

/-- **Classical TST gives the Kassel rate.** With the classical harmonic count of `n ≥ 1`
transition-state oscillators (taken as `0` below zero energy) and the classical density of
`n + 1` reactant oscillators, the microcanonical TST rate is the Kassel rate `ν̄ (1 − E₀/E)ⁿ`
at every energy. -/
theorem tstMicrocanonicalRate_classical_eq_kassel {n : ℕ} (hn : 0 < n) (m h : ℝ)
    (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ) (E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀) (E : ℝ) :
    tstMicrocanonicalRate m h E₀ (fun ε => classicalSumStates h νts (max ε 0))
        (classicalDensity h ν) E =
      kasselRate ν νts E₀ E := by
  sorry

end Coelestis.RateTheory
