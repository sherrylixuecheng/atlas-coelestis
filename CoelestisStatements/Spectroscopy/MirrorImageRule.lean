import CoelestisStatements.VibrationRotation.FranckCondon

/-!
# SP-15 · Mirror-image rule between absorption and emission (displaced harmonic model) (statement)

**Theory.** Lewschin's mirror-image rule (1931): the absorption band of a molecule and its
emission (fluorescence) band are, to a good approximation, mirror images of each other in
frequency, reflected about the purely electronic 0–0 line. In the simplest vibronic model
(one vibrational mode, harmonic, equal frequencies in both electronic states, minima displaced
by `d`, Condon approximation, zero temperature) the rule is exact: the absorption progression
`0 → k′` at energy `E₀₀ + k ħω` and the emission progression `0′ → k` at energy `E₀₀ − k ħω`
carry the same Poisson Franck–Condon weights `e^{−S} S^k / k!`, `S = d²/2` the Huang–Rhys factor.

**Setting (the model, stated explicitly).**
* The vibronic model and its Franck–Condon factors are those of VR-08
  (`Coelestis.VibrationRotation`, natural units `ħ = m = ω = 1` for the vibrational overlaps):
  `lowerLowering d` is the lowering operator of an *initial* oscillator whose minimum lies at
  `X = −d` in the coordinate of the *final* oscillator, written in the final oscillator's number
  basis, and `fcFactor d k = |⟨k|0⟩|²` with `fcAmplitude d` its normalized ground state.
* **Absorption** (lower state `v = 0` → upper `v′ = k`): the final basis is the upper oscillator's,
  and the lower minimum sits at `−d` relative to the upper one, so the operator is
  `lowerLowering d` and the weights are `|⟨k′|0⟩|² = fcFactor d k`.
* **Emission** (upper `v′ = 0` → lower `v = k`): the roles are exchanged. The final basis is the
  lower oscillator's, in which the upper minimum sits at `+d`; this is the *reverse displacement*
  `d ↦ −d`, so the operator is `lowerLowering (−d)` and the weights are
  `|⟨k|0′⟩|² = fcFactor (−d) k`.
* `E₀₀` is the 0–0 (adiabatic) transition energy and `ħω` (written `hw`) the common vibrational
  quantum, both real numbers in the same energy unit; `hw ≠ 0` is assumed where lines must be
  distinct (physically `hw > 0`).
* **Stick spectra as weight functions on energies.** `stickSpectrum pos w E = Σ_k [pos k = E] w k`
  puts weight `w k` at energy `pos k` (coinciding lines add). `absorptionSpectrum E₀₀ hw d` has
  lines at `E₀₀ + k hw` with weights `fcFactor d k`; `emissionSpectrum E₀₀ hw d` has lines at
  `E₀₀ − k hw` with weights `fcFactor (−d) k`.
* **Condon approximation, reduced line shapes.** The electronic transition dipole is constant, so
  the relative intensities are the Franck–Condon factors. The `ν` (absorption) and `ν³`
  (spontaneous emission) frequency prefactors of measured spectra are **not** included: the rule
  is stated for the reduced (Franck–Condon-weighted) line shapes `ε(ν)/ν` and `F(ν)/ν³`.
* **Zero temperature:** only `v = 0` (absorption) and `v′ = 0` (emission, after vibrational
  relaxation, Kasha) are populated.

**What is proved.** Emission weights are Poisson with the same `S` (`emission_fcFactor_eq_poisson`),
because the Franck–Condon factors are even in `d` (`fcFactor_neg`, `|⟨k|0′⟩| = |⟨k′|0⟩|`); every
normalized upper-state ground state in the lower basis has these weights (`emission_franckCondon`,
from VR-08 `franckCondon` at `−d`); the absorption and emission line at `E₀₀ ± k hw` has weight
`e^{−S} S^k/k!` (`absorptionSpectrum_apply`, `emissionSpectrum_apply`); both spectra are
normalized as weight functions on `ℝ` (`absorptionSpectrum_hasSum_one`,
`emissionSpectrum_hasSum_one`); and the **mirror-image rule**
`emission(E) = absorption(2E₀₀ − E)` for every energy `E` (`mirrorImage`), also for spectra built
from arbitrary normalized ground states (`mirrorImage_of_states`).

**Not covered.** Frequency change between the states, Duschinsky rotation, several modes,
Herzberg–Teller (non-Condon) intensity, hot bands and thermal populations (`T > 0`), anharmonicity,
line broadening, solvent relaxation (Stokes shift beyond the displaced-oscillator reorganization),
and the `ν`, `ν³` prefactors of real absorption and emission spectra.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Spectroscopy/MirrorImageRule.lean` under the same names.
-/

namespace Coelestis.Spectroscopy

open Coelestis.VibrationRotation BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- Stick spectrum: weight `w k` at energy `pos k`, as a weight function on energies
(coinciding lines add). -/
noncomputable def stickSpectrum (pos : ℕ → ℝ) (w : ℕ → ℝ) (E : ℝ) : ℝ :=
  ∑' k, if pos k = E then w k else 0

/-- Zero-temperature absorption stick spectrum: line `0 → k′` at `E₀₀ + k ħω` with weight
`|⟨k′|0⟩|² = fcFactor d k`. -/
noncomputable def absorptionSpectrum (E00 hw d : ℝ) : ℝ → ℝ :=
  stickSpectrum (fun k => E00 + k * hw) (fcFactor d)

/-- Zero-temperature emission stick spectrum: line `0′ → k` at `E₀₀ − k ħω` with weight
`|⟨k|0′⟩|² = fcFactor (−d) k` (reverse displacement). -/
noncomputable def emissionSpectrum (E00 hw d : ℝ) : ℝ → ℝ :=
  stickSpectrum (fun k => E00 - k * hw) (fcFactor (-d))

/-- **Displacement symmetry.** `|⟨k|0′⟩|² = |⟨k′|0⟩|²`: Franck–Condon factors are even in `d`. -/
theorem fcFactor_neg (d : ℝ) (k : ℕ) : fcFactor (-d) k = fcFactor d k := by
  sorry

/-- **Emission weights are Poisson with the same Huang–Rhys factor.** -/
theorem emission_fcFactor_eq_poisson (d : ℝ) (k : ℕ) :
    fcFactor (-d) k = Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  sorry

/-- **Emission Franck–Condon factors for any upper-state ground state.** A normalized state `ψ`
in the lower oscillator's number basis annihilated by the upper oscillator's lowering operator
(`lowerLowering (−d) ψ = 0`) has `|⟨k|ψ⟩|² = e^{−S} S^k/k!` with `S = d²/2`. -/
theorem emission_franckCondon (d : ℝ) (ψ : FormalFock Unit ℂ) (hVac : lowerLowering (-d) ψ = 0)
    (hNorm : HasSum (fun n : ℕ => ‖ψ.coeff (Finsupp.single () n)‖ ^ 2) 1) (k : ℕ) :
    ‖ψ.coeff (Finsupp.single () k)‖ ^ 2 =
      Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  sorry

/-- **Absorption line weights.** The line at `E₀₀ + k ħω` has weight `e^{−S} S^k/k!`. -/
theorem absorptionSpectrum_apply (E00 hw d : ℝ) (hhw : hw ≠ 0) (k : ℕ) :
    absorptionSpectrum E00 hw d (E00 + k * hw) =
      Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  sorry

/-- **Emission line weights.** The line at `E₀₀ − k ħω` has weight `e^{−S} S^k/k!`. -/
theorem emissionSpectrum_apply (E00 hw d : ℝ) (hhw : hw ≠ 0) (k : ℕ) :
    emissionSpectrum E00 hw d (E00 - k * hw) =
      Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  sorry

/-- **Normalization of the absorption spectrum** (sum over all energies). -/
theorem absorptionSpectrum_hasSum_one (E00 hw d : ℝ) (hhw : hw ≠ 0) :
    HasSum (absorptionSpectrum E00 hw d) 1 := by
  sorry

/-- **Normalization of the emission spectrum** (sum over all energies). -/
theorem emissionSpectrum_hasSum_one (E00 hw d : ℝ) (hhw : hw ≠ 0) :
    HasSum (emissionSpectrum E00 hw d) 1 := by
  sorry

/-- **Mirror-image rule.** The emission spectrum is the reflection of the absorption spectrum
about the 0–0 energy: `emission(E) = absorption(2E₀₀ − E)` for every energy `E`. -/
theorem mirrorImage (E00 hw d : ℝ) (E : ℝ) :
    emissionSpectrum E00 hw d E = absorptionSpectrum E00 hw d (2 * E00 - E) := by
  sorry

/-- **Mirror-image rule for arbitrary ground states.** If `ψa` is a normalized lower-state
ground state in the upper basis (`lowerLowering d ψa = 0`) and `ψe` a normalized upper-state
ground state in the lower basis (`lowerLowering (−d) ψe = 0`), the absorption stick spectrum
(lines `E₀₀ + k ħω`, weights `|⟨k′|ψa⟩|²`) and the emission stick spectrum (lines `E₀₀ − k ħω`,
weights `|⟨k|ψe⟩|²`) are mirror images about `E₀₀`. -/
theorem mirrorImage_of_states (E00 hw d : ℝ) (ψa ψe : FormalFock Unit ℂ)
    (hVacA : lowerLowering d ψa = 0)
    (hNormA : HasSum (fun n : ℕ => ‖ψa.coeff (Finsupp.single () n)‖ ^ 2) 1)
    (hVacE : lowerLowering (-d) ψe = 0)
    (hNormE : HasSum (fun n : ℕ => ‖ψe.coeff (Finsupp.single () n)‖ ^ 2) 1) (E : ℝ) :
    stickSpectrum (fun k => E00 - k * hw) (fun k => ‖ψe.coeff (Finsupp.single () k)‖ ^ 2) E =
      stickSpectrum (fun k => E00 + k * hw) (fun k => ‖ψa.coeff (Finsupp.single () k)‖ ^ 2)
        (2 * E00 - E) := by
  sorry

/-- Proof auxiliary · Huang–Rhys factor is invariant under displacement reversal. -/
theorem huangRhys_neg (d : ℝ) : huangRhys (-d) = huangRhys d := by
  sorry

/-- Formalization result · An isolated stick has its assigned weight under injective line positions. -/
theorem stickSpectrum_apply_of_injective (pos : ℕ → ℝ) (w : ℕ → ℝ)
    (hinj : Function.Injective pos) (j : ℕ) : stickSpectrum pos w (pos j) = w j := by
  sorry

/-- Formalization result · Injective line placement preserves the total stick weight. -/
theorem stickSpectrum_hasSum (pos : ℕ → ℝ) (w : ℕ → ℝ) {a : ℝ}
    (hinj : Function.Injective pos) (hw : HasSum w a) : HasSum (stickSpectrum pos w) a := by
  sorry

/-- Formalization result · Reflection identity for two equally spaced stick spectra. -/
theorem stickSpectrum_reflect (E00 hw : ℝ) (w : ℕ → ℝ) (E : ℝ) :
    stickSpectrum (fun k => E00 - k * hw) w E =
      stickSpectrum (fun k => E00 + k * hw) w (2 * E00 - E) := by
  sorry

end Coelestis.Spectroscopy
