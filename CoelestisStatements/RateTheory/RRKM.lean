import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# RT-07 · RRKM theory and its classical (Kassel) limit (statement)

**Theory.** RRKM theory gives the microcanonical unimolecular rate constant of an energized
molecule with internal energy `E` above the threshold `E₀` as
`k(E) = N‡(E − E₀) / (h ρ(E))`,
where `N‡(ε)` is the sum of states of the transition state (reaction coordinate removed) with
non-fixed energy up to `ε`, `ρ(E)` is the density of states of the reactant and `h` is
Planck's constant. With classical harmonic counts for a reactant of `s` oscillators
(frequencies `ν₀, …, ν_{s−1}`) and a transition state with `s − 1` oscillators (frequencies
`ν‡₀, …, ν‡_{s−2}`) it reduces to the Kassel (classical RRK) form
`k(E) = ν̄ (1 − E₀/E)^{s−1}`, `ν̄ = Π νᵢ / Π ν‡ᵢ`.

**Setting.** The RRKM formula is the *defining* expression of `k(E)`, taken from the
statistical assumptions of the theory, which are not derived here: rapid intramolecular
energy redistribution (ergodicity, a microcanonical ensemble of the energized molecule at every
energy), a transition-state dividing surface that is crossed at most once (no recrossing),
and no tunnelling. Below threshold the rate is set to zero by convention: `k(E) = 0` for
`E ≤ E₀`. To avoid natural-number subtraction the number of oscillators is written `s = n + 1`:
the reactant has frequencies `ν : Fin (n+1) → ℝ` and the transition state `ν‡ : Fin n → ℝ`.
The classical harmonic sum of states of `m` oscillators is `N(E) = E^m / (m! Π h νᵢ)`, and the
classical density of states of `n + 1` oscillators is `ρ(E) = E^n / (n! Π h νᵢ)`. Positivity of
`h`, of all frequencies and of `E₀` are explicit hypotheses where used.

**Results.**
* `classicalSumStates_hasDerivAt`: the classical density of states is the energy derivative of
  the classical sum of states, `dN/dE = ρ(E)`.
* `rrkm_classical_eq_kassel`: with classical counts, the RRKM rate equals the Kassel rate for
  every energy (both vanish for `E ≤ E₀`).
* `rrkm_classical_strictMonoOn`: for `s ≥ 2` oscillators the classical RRKM rate is strictly
  increasing in `E` above `E₀`.
* `rrkm_classical_tendsto_atTop`: the classical RRKM rate tends to `ν̄ = Π νᵢ / Π ν‡ᵢ` as
  `E → ∞`.
* `rrkm_classical_thermal_average`: the canonical (high-pressure) average
  `∫ k(E) ρ(E) e^{−E/k_BT} dE / ∫ ρ(E) e^{−E/k_BT} dE` of the classical RRKM rate is the
  Arrhenius form `ν̄ e^{−E₀/k_BT}`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/RateTheory/RRKM.lean` under the same names.

**Proof sketch.** `Π_{i<m} h νᵢ = h^m Π νᵢ`, so the ratio
`(E−E₀)^n/(n! hⁿ Πν‡) / (h · Eⁿ/(n! h^{n+1} Πν))` simplifies to `ν̄ ((E−E₀)/E)ⁿ`. The derivative
is the power rule together with `(n+1)! = (n+1) · n!`. Monotonicity: `1 − E₀/E` is positive and
strictly increasing for `E > E₀ > 0`, and `x ↦ xⁿ` is strictly increasing on `x ≥ 0` for `n ≥ 1`.
The limit uses `E₀/E → 0`. For the thermal average, `k(E) ρ(E) = N‡(E − E₀)/h` vanishes for
`E ≤ E₀`; shifting `E ↦ E − E₀` and Euler's integral `∫₀^∞ Eⁿ e^{−E/θ} dE = n! θ^{n+1}`
(Mathlib's `Real.integral_rpow_mul_exp_neg_mul_Ioi` with `Γ(n+1) = n!`) give numerator and
denominator in closed form.

**Not covered.** Quantum (direct or Beyer–Swinehart) state counting and the Whitten–Rabinovitch
approximation; conservation of angular momentum and centrifugal corrections; reaction-path
degeneracy; tunnelling and recrossing corrections; the derivation of the RRKM formula from
the statistical assumptions; collisional energy transfer and pressure fall-off via the
Lindemann scheme of RT-04 (only the high-pressure canonical average is treated).

Catalogue id: RT-07.
-/

namespace Coelestis.RateTheory

open Filter Topology Set Finset MeasureTheory

/-- RRKM microcanonical rate constant `k(E) = N‡(E − E₀) / (h ρ(E))` for a transition-state
sum of states `Nts`, a reactant density of states `ρ`, Planck's constant `h` and threshold
energy `E₀`; by convention `k(E) = 0` for `E ≤ E₀`. -/
noncomputable def rrkmRate (Nts ρ : ℝ → ℝ) (h E₀ E : ℝ) : ℝ :=
  if E ≤ E₀ then 0 else Nts (E - E₀) / (h * ρ E)

/-- Classical harmonic sum of states of `m` oscillators with frequencies `ν`:
`N(E) = E^m / (m! Π h νᵢ)`. -/
noncomputable def classicalSumStates {m : ℕ} (h : ℝ) (ν : Fin m → ℝ) (E : ℝ) : ℝ :=
  E ^ m / ((m.factorial : ℝ) * ∏ i, h * ν i)

/-- Classical harmonic density of states of `n + 1` oscillators with frequencies `ν`:
`ρ(E) = Eⁿ / (n! Π h νᵢ)`. -/
noncomputable def classicalDensity {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (E : ℝ) : ℝ :=
  E ^ n / ((n.factorial : ℝ) * ∏ i, h * ν i)

/-- Kassel (classical RRK) rate `k(E) = ν̄ (1 − E₀/E)ⁿ` for `n + 1` reactant oscillators, with
`ν̄ = Π νᵢ / Π ν‡ᵢ`; `k(E) = 0` for `E ≤ E₀`. -/
noncomputable def kasselRate {n : ℕ} (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ) (E₀ E : ℝ) : ℝ :=
  if E ≤ E₀ then 0 else ((∏ i, ν i) / ∏ i, νts i) * (1 - E₀ / E) ^ n

/-- **Classical density of states.** `ρ(E) = dN/dE` for `n + 1` classical oscillators. -/
theorem classicalSumStates_hasDerivAt {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (E : ℝ) :
    HasDerivAt (classicalSumStates h ν) (classicalDensity h ν E) E := by
  sorry

/-- **RRKM → Kassel.** With classical harmonic counts (`n` transition-state oscillators,
`n + 1` reactant oscillators), the RRKM rate equals the Kassel rate
`ν̄ (1 − E₀/E)ⁿ` for `E > E₀`, and both are `0` for `E ≤ E₀`. -/
theorem rrkm_classical_eq_kassel {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ)
    (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀)
    (E : ℝ) :
    rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀ E =
      kasselRate ν νts E₀ E := by
  sorry

/-- **Monotonicity.** For `s = n + 1 ≥ 2` oscillators the classical RRKM rate is strictly
increasing in `E` on `E > E₀`. -/
theorem rrkm_classical_strictMonoOn {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ)
    (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀)
    (hn : 0 < n) :
    StrictMonoOn (rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀)
      (Ioi E₀) := by
  sorry

/-- **High-energy limit.** The classical RRKM rate tends to `ν̄ = Π νᵢ / Π ν‡ᵢ` as `E → ∞`. -/
theorem rrkm_classical_tendsto_atTop {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ) (νts : Fin n → ℝ)
    (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i) (hE₀ : 0 < E₀) :
    Tendsto (rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀) atTop
      (𝓝 ((∏ i, ν i) / ∏ i, νts i)) := by
  sorry

/-- **High-pressure thermal average (Arrhenius form).** Averaging the classical RRKM rate over
the canonical distribution of reactant energies, `∫ k(E) ρ(E) e^{−E/k_BT} dE / Q` with the
classical partition function `Q = ∫ ρ(E) e^{−E/k_BT} dE` (integrals over `E > 0`), gives
`ν̄ e^{−E₀/k_BT}`. -/
theorem rrkm_classical_thermal_average {n : ℕ} (h : ℝ) (ν : Fin (n + 1) → ℝ)
    (νts : Fin n → ℝ) (E₀ : ℝ) (hh : 0 < h) (hν : ∀ i, 0 < ν i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    (∫ E in Ioi (0 : ℝ), rrkmRate (classicalSumStates h νts) (classicalDensity h ν) h E₀ E *
        classicalDensity h ν E * Real.exp (-E / (kB * T))) /
      (∫ E in Ioi (0 : ℝ), classicalDensity h ν E * Real.exp (-E / (kB * T))) =
      ((∏ i, ν i) / ∏ i, νts i) * Real.exp (-E₀ / (kB * T)) := by
  sorry

end Coelestis.RateTheory
