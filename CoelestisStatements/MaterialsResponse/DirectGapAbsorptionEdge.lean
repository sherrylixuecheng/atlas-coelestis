import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MR-35 · Direct-gap absorption edge: `α(ω) ∝ √(ħω − E_g)` from the joint density of states

**Theory.** In a direct-gap semiconductor with a parabolic conduction band
`E_c(k) = E_g + ħ²|k|²/(2m_e)` and a parabolic valence band `E_v(k) = −ħ²|k|²/(2m_h)` (both
extrema at `k = 0`), a photon of energy `ħω` drives vertical (`k`-conserving) transitions of
energy `E_c(k) − E_v(k) = E_g + ħ²|k|²/(2μ)`, `1/μ = 1/m_e + 1/m_h`. By Fermi's golden rule with a
`k`-independent matrix element the absorption coefficient is a prefactor times the joint density
of states `J(ħω)`, the number of transitions per unit crystal volume per unit transition energy:

  `J(E) = d/dE [ 2/(2π)³ · vol{k : E_c(k) − E_v(k) ≤ E} ]
        = (2μ/ħ²)^{3/2} √(E − E_g) / (2π²)`  (`J(E) = 0` for `E ≤ E_g`).

Hence `α(ω) = K(ω) (2μ/ħ²)^{3/2} √(ħω − E_g)/(2π²)` above the gap and `α(ω) = 0` below it; for a
constant prefactor `K` this is the textbook law `α ∝ √(ħω − E_g)`.

**Setting.** `k`-space is `EuclideanSpace ℝ (Fin 3)` with Mathlib's Lebesgue measure. The counting
function `jointStateCount` is the continuum (thermodynamic-limit) count of `k`-states per unit volume
with spin degeneracy 2 (spin-conserving transitions), as in BS-02. The Dirac delta of the golden
rule is represented by the derivative of this counting function (hypothesis `hGolden`).

**Assumptions (explicit hypotheses).**
* `0 < m_e`, `0 < m_h` (hypotheses `hme`, `hmh`): both bands are parabolic with positive effective
  masses (conduction band curving up, valence band curving down); `0 < ħ` (`hhbar`).
* Golden rule with constant matrix element (`hGolden`): `α(ω) = K(ω) · dN_J/dE |_{E = ħω}`.
  `K` collects `|M|²` and the optical prefactor (refractive index, `1/ω` or `ω` factors depending
  on the coupling convention); it may depend on `ω` but not on `k`. The textbook proportionality
  `α ∝ √(ħω − E_g)` is the case of constant `K`.
* `E_g` is any real number; for a semiconductor `E_g > 0`, but the algebra does not use it.

**Version.** Allowed direct transitions in three dimensions between two isotropic parabolic bands,
one-electron picture, zero temperature occupation (valence band full, conduction band empty).

**Not covered.** The golden-rule derivation itself and the Dirac delta; the `k · p` origin of the
matrix element; forbidden direct transitions (`α ∝ (ħω − E_g)^{3/2}`); indirect (phonon-assisted)
transitions (`α ∝ (ħω − E_g ± ħΩ)²`); excitonic (Elliott–Sommerfeld) enhancement; nonparabolicity,
anisotropic or degenerate valence bands (heavy/light holes add their contributions); Urbach tails;
band filling (Burstein–Moss) and finite temperature; Tauc plots for amorphous materials; lower
dimensions (step-like 2D and `1/√` 1D joint densities).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
Catalogue id: not yet assigned. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.MaterialsResponse

open Real MeasureTheory

/-- Parabolic conduction band with its minimum `E_g` at `k = 0`: `E_c(k) = E_g + ħ²|k|²/(2m_e)`. -/
def conductionBandEnergy (Eg me hbar : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Eg + hbar ^ 2 * ‖k‖ ^ 2 / (2 * me)

/-- Parabolic valence band with its maximum `0` at `k = 0`: `E_v(k) = −ħ²|k|²/(2m_h)`. -/
def valenceBandEnergy (mh hbar : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(hbar ^ 2 * ‖k‖ ^ 2 / (2 * mh))

/-- Reduced electron–hole mass `μ = m_e m_h/(m_e + m_h)`. -/
def bandReducedMass (me mh : ℝ) : ℝ := me * mh / (me + mh)

/-- Number of vertical transitions per unit crystal volume with transition energy at most `E`:
two spin states times `1/(2π)³` states per unit `k`-volume times the volume of
`{k : E_c(k) − E_v(k) ≤ E}`. -/
def jointStateCount (Eg me mh hbar E : ℝ) : ℝ :=
  2 / (2 * π) ^ 3 *
    (volume {k : EuclideanSpace ℝ (Fin 3) |
      conductionBandEnergy Eg me hbar k - valenceBandEnergy mh hbar k ≤ E}).toReal

/-- Closed form of the joint density of states, `(2μ/ħ²)^{3/2} √(E − E_g)/(2π²)`; Mathlib's
`√` of a negative number is `0`, so this vanishes below the gap. -/
def jointDensityOfStates (Eg me mh hbar E : ℝ) : ℝ :=
  (2 * bandReducedMass me mh / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2) * Real.sqrt (E - Eg)

/-- **Vertical transition energy.** `E_c(k) − E_v(k) = E_g + ħ²|k|²/(2μ)`. -/
theorem conduction_sub_valence {Eg me mh hbar : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (k : EuclideanSpace ℝ (Fin 3)) :
    conductionBandEnergy Eg me hbar k - valenceBandEnergy mh hbar k =
      Eg + hbar ^ 2 * ‖k‖ ^ 2 / (2 * bandReducedMass me mh) := by
  sorry

/-- **No transitions below the gap.** -/
theorem jointStateCount_of_lt {Eg me mh hbar E : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hBelow : E < Eg) :
    jointStateCount Eg me mh hbar E = 0 := by
  sorry

/-- **Joint state count above the gap.** `N_J(E) = (2μ(E − E_g)/ħ²)^{3/2}/(3π²)` for `E ≥ E_g`. -/
theorem jointStateCount_of_le {Eg me mh hbar E : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hhbar : 0 < hbar) (hAbove : Eg ≤ E) :
    jointStateCount Eg me mh hbar E =
      (2 * bandReducedMass me mh * (E - Eg) / hbar ^ 2) ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
  sorry

/-- **Joint density of states.** At every energy, including the band edge `E = E_g`, the joint
state count is differentiable with derivative `(2μ/ħ²)^{3/2} √(E − E_g)/(2π²)` (zero for
`E ≤ E_g`). -/
theorem hasDerivAt_jointStateCount {Eg me mh hbar : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hhbar : 0 < hbar) (E : ℝ) :
    HasDerivAt (jointStateCount Eg me mh hbar) (jointDensityOfStates Eg me mh hbar E) E := by
  sorry

/-- **Headline: direct-gap absorption edge.** If the absorption coefficient is the golden-rule
prefactor `K(ω)` times the joint density of states at `ħω`, then `α` vanishes for `ħω ≤ E_g`,
equals `K(ω) (2μ/ħ²)^{3/2} √(ħω − E_g)/(2π²)` at every frequency, and is positive above the
gap wherever `K(ω) > 0`. -/
theorem direct_gap_absorption_edge {Eg me mh hbar : ℝ} (hme : 0 < me) (hmh : 0 < mh)
    (hhbar : 0 < hbar) (K α : ℝ → ℝ)
    (hGolden : ∀ ω, α ω = K ω * deriv (jointStateCount Eg me mh hbar) (hbar * ω)) :
    (∀ ω, hbar * ω ≤ Eg → α ω = 0) ∧
      (∀ ω, α ω = K ω * ((2 * bandReducedMass me mh / hbar ^ 2) ^ (3 / 2 : ℝ) / (2 * π ^ 2)) *
        Real.sqrt (hbar * ω - Eg)) ∧
      ∀ ω, Eg < hbar * ω → 0 < K ω → 0 < α ω := by
  sorry

end Coelestis.MaterialsResponse
