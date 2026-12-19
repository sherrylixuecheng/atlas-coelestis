import CoelestisStatements.Spectroscopy.FermiGoldenRule
import PhotoLean.Forster.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# SP-14 · Dexter exchange energy transfer (statement)

**Theory (Dexter, 1953).** An excited donor `D*` transfers its excitation to an acceptor `A`
(`D* A → D A*`) through the electron-exchange part of the Coulomb interaction. In the weak-coupling
(golden-rule) regime the rate is `(2π/ħ) |V_ex|² · J`, where `V_ex` is the electronic exchange
matrix element and `J = ∫ f̂_D(E) ε̂_A(E) dE` is the overlap of the donor emission spectrum `f_D` and
the acceptor absorption spectrum `ε_A`, *each normalized to unit area*. The exchange matrix element
involves the overlap of donor and acceptor orbitals and decays exponentially with the separation
`R`: `|V_ex(R)|² = K₀ exp(−2R/L)` with an effective length `L`. Hence

  `k_ET = K · J · exp(−2R/L)`,  `K = 2π K₀ / ħ`.

Because both spectra are normalized, `J` does not see the strengths (oscillator strengths, molar
absorption coefficients) of the donor and acceptor transitions, unlike Förster transfer (SP-07,
where the rate is proportional to the acceptor absorption coefficient and to the donor's radiative
rate), and the rate falls off exponentially rather than as `R⁻⁶`.

**Setting.** Energies are real numbers. `fD` (donor emission) and `εA` (acceptor absorption) are
real functions of photon energy; `dexterNormalize f = f / ∫ f` rescales a spectrum to unit area
(`integral_dexterNormalize`, when `∫ f > 0`). The vibronic final states of the pair are labelled by
the energy mismatch `E = E_f − E_i` = (energy absorbed by `A`) − (energy emitted by `D`); their
weighted density is the cross-correlation `ρ(E) = ∫ f̂_D(x) ε̂_A(x + E) dx`
(`dexterMismatchDensity`), whose value on the energy shell `E = 0` is `J`
(`dexterMismatchDensity_zero`). The derivation (`dexter_golden_rule`) feeds this density and the
constant matrix element `V_ex(R)` into the Fermi golden rule of SP-05 (`fermi_golden_rule`, first
order in `V_ex`, long-time limit). `dexterRate K J L R = K J exp(−2R/L)` is the rate law; it is
compared with the Förster rate `PhotoLean.Forster.fretRate τ_D R₀⁶ R = (1/τ_D)(R₀⁶/R⁶)` of SP-07.

**Assumptions, all explicit.** `ħ > 0`; `|V_ex(R)|² = K₀ exp(−2R/L)` for every `R` (the
exponential decay is a hypothesis, not derived from orbitals); the spectra are non-negative and
integrable; the acceptor spectrum is continuous and bounded (this makes `ρ` continuous at the
shell, as the golden rule needs). The factorization of the vibronic matrix element into
`V_ex × (Franck–Condon overlap)` (Condon approximation), which identifies the weighted density of
final states with `ρ`, is the modelling step built into `dexterMismatchDensity`.

**Not covered.** The exponential form of `V_ex(R)` from orbital tails, and the value of `K₀`;
spin selection rules: that the exchange element is nonzero for total-spin-conserving pairs
(e.g. triplet–triplet `³D* ¹A → ¹D ³A*`) while the dipole–dipole (Förster) term vanishes for
spin-forbidden transitions is not formalized — the theorems only show the rate law contains no
oscillator-strength factor (`dexterOverlap_smul`); superexchange through bridges; orientation
dependence; higher orders in `V_ex`; incoherent averaging over donor–acceptor distances.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Spectroscopy/DexterTransfer.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SP-14
(propositions SP-14.1–SP-14.9).
-/

open MeasureTheory Real Filter
open scoped Topology

namespace Coelestis.Spectroscopy

/-- A spectrum rescaled to unit area: `f̂(E) = f(E) / ∫ f`. -/
noncomputable def dexterNormalize (f : ℝ → ℝ) : ℝ → ℝ := fun E => f E / ∫ x, f x

/-- Dexter's spectral overlap `J = ∫ f̂_D(E) ε̂_A(E) dE` of the unit-area donor emission and
acceptor absorption spectra. -/
noncomputable def dexterOverlap (fD εA : ℝ → ℝ) : ℝ :=
  ∫ E, dexterNormalize fD E * dexterNormalize εA E

/-- Weighted density of donor–acceptor final states at energy mismatch `E` (absorbed minus
emitted energy): `ρ(E) = ∫ f̂_D(x) ε̂_A(x + E) dx`. -/
noncomputable def dexterMismatchDensity (fD εA : ℝ → ℝ) (E : ℝ) : ℝ :=
  ∫ x, dexterNormalize fD x * dexterNormalize εA (x + E)

/-- Dexter rate law `k(R) = K · J · exp(−2R/L)`. -/
noncomputable def dexterRate (K J L R : ℝ) : ℝ := K * J * Real.exp (-2 * R / L)

/-- Proof auxiliary · Density normalization cancels positive rescaling. -/
theorem dexterNormalize_smul (f : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    dexterNormalize (fun E => c * f E) = dexterNormalize f := by
  sorry

/-- Proof auxiliary · Normalized density is nonnegative. -/
theorem dexterNormalize_nonneg {f : ℝ → ℝ} (hf : ∀ E, 0 ≤ f E) (E : ℝ) :
    0 ≤ dexterNormalize f E := by
  sorry

/-- **SP-14.1 · Normalized spectra have unit area.** If `∫ f > 0` then `∫ f̂ = 1`. -/
theorem integral_dexterNormalize (f : ℝ → ℝ) (hArea : 0 < ∫ x, f x) :
    ∫ E, dexterNormalize f E = 1 := by
  sorry

/-- **SP-14.2 · On the energy shell the final-state density is the spectral overlap:**
`ρ(0) = J`. -/
theorem dexterMismatchDensity_zero (fD εA : ℝ → ℝ) :
    dexterMismatchDensity fD εA 0 = dexterOverlap fD εA := by
  sorry

/-- Dexter mismatch density equals a reflected convolution. -/
theorem dexterMismatchDensity_eq_convolution (fD εA : ℝ → ℝ) :
    dexterMismatchDensity fD εA =
      convolution (fun t => dexterNormalize fD (-t)) (dexterNormalize εA)
        (ContinuousLinearMap.mul ℝ ℝ) volume := by
  sorry

/-- **SP-14.3 · Dexter rate from the Fermi golden rule.** With `ħ > 0`, an exchange matrix
element with `|V_ex(R)|² = K₀ exp(−2R/L)`, non-negative integrable donor emission and acceptor
absorption spectra, the acceptor spectrum continuous and bounded, the first-order transition rate
into the final states of density `ρ = dexterMismatchDensity` tends, as `t → ∞`, to
`k_ET = K J exp(−2R/L)` with `K = 2πK₀/ħ` and `J = dexterOverlap fD εA`. -/
theorem dexter_golden_rule {hbar : ℝ} (hhbar : 0 < hbar) {K₀ L : ℝ}
    (Vex : ℝ → ℂ) (hVex : ∀ R, ‖Vex R‖ ^ 2 = K₀ * Real.exp (-2 * R / L))
    (fD εA : ℝ → ℝ) (hfD_int : Integrable fD) (hfD : ∀ E, 0 ≤ fD E)
    (hεA_int : Integrable εA) (hεA : ∀ E, 0 ≤ εA E) (hεA_cont : Continuous εA)
    (hεA_bdd : BddAbove (Set.range fun E => |εA E|)) (R : ℝ) :
    Tendsto
      (fun t : ℝ => (1 / t) *
        ∫ E : ℝ, ‖firstOrderAmplitude hbar (Vex R) (E / hbar) t‖ ^ 2 *
          dexterMismatchDensity fD εA E)
      atTop (𝓝 (dexterRate (2 * π * K₀ / hbar) (dexterOverlap fD εA) L R)) := by
  sorry

/-- **SP-14.4 · `J` is independent of the transition strengths.** Rescaling the donor emission
spectrum by `c ≠ 0` and the acceptor absorption spectrum by `d ≠ 0` (e.g. changing the oscillator
strengths) leaves `J` unchanged. -/
theorem dexterOverlap_smul (fD εA : ℝ → ℝ) {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    dexterOverlap (fun E => c * fD E) (fun E => d * εA E) = dexterOverlap fD εA := by
  sorry

/-- **SP-14.5 · `J ≥ 0`** for non-negative spectra. -/
theorem dexterOverlap_nonneg {fD εA : ℝ → ℝ} (hfD : ∀ E, 0 ≤ fD E) (hεA : ∀ E, 0 ≤ εA E) :
    0 ≤ dexterOverlap fD εA := by
  sorry

/-- **SP-14.6 · `J` is at most the peak of the normalized acceptor spectrum.** For an integrable
non-negative donor spectrum of positive area and a measurable non-negative acceptor spectrum whose
unit-area version is bounded by `C`, `J ≤ C`. -/
theorem dexterOverlap_le {fD εA : ℝ → ℝ} {C : ℝ}
    (hfD_int : Integrable fD) (hfD : ∀ E, 0 ≤ fD E) (hArea : 0 < ∫ x, fD x)
    (hεA_meas : AEStronglyMeasurable εA) (hεA : ∀ E, 0 ≤ εA E)
    (hC : ∀ E, dexterNormalize εA E ≤ C) :
    dexterOverlap fD εA ≤ C := by
  sorry

/-- **SP-14.7 · Distance ratio.** `k(R₁)/k(R₂) = exp(−2(R₁ − R₂)/L)` when `K J ≠ 0`. -/
theorem dexterRate_div (K J L R₁ R₂ : ℝ) (hKJ : K * J ≠ 0) :
    dexterRate K J L R₁ / dexterRate K J L R₂ = Real.exp (-2 * (R₁ - R₂) / L) := by
  sorry

/-- **SP-14.8 · The Dexter rate decreases strictly with distance** when `K J > 0` and `L > 0`. -/
theorem dexterRate_strictAnti {K J L : ℝ} (hKJ : 0 < K * J) (hL : 0 < L) :
    StrictAnti (dexterRate K J L) := by
  sorry

/-- **SP-14.9 · Exchange transfer is eventually slower than Förster transfer.** For any
prefactors `K`, `J`, any `L > 0`, and any Förster rate `(1/τ_D)(R₀⁶/R⁶)` with `τ_D > 0`,
`R₀⁶ > 0`, the Dexter rate lies below the Förster rate at all sufficiently large separations. -/
theorem dexterRate_eventually_lt_fretRate {K J L tauD r6 : ℝ} (hL : 0 < L)
    (htauD : 0 < tauD) (hr6 : 0 < r6) :
    ∀ᶠ R in atTop, dexterRate K J L R < PhotoLean.Forster.fretRate tauD r6 R := by
  sorry

end Coelestis.Spectroscopy
