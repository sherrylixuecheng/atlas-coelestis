import Coelestis.VibrationRotation.FranckCondon

/-!
# SP-15 · Mirror-image rule between absorption and emission (displaced harmonic model) (proof)

Proofs of the statements in `CoelestisStatements/Spectroscopy/MirrorImageRule.lean`, under the
same names; the module docstring there lists the setting, every assumption and what is not
covered. Catalogue id SP-15.

**Proof sketch.** The Huang–Rhys factor `S = d²/2` is even in `d`, so VR-08's Poisson formula
(`fcFactor_eq_poisson`, `franckCondon`) at `−d` gives the emission weights. For `ħω ≠ 0` the line
positions `E₀₀ ± k ħω` are injective in `k`, so each line's weight is the single term of the
defining sum and the spectrum's sum over all energies is the sum of the Franck–Condon factors,
`1` by `fcFactor_hasSum_one`. The reflection `E ↦ 2E₀₀ − E` maps the condition
`E₀₀ − k ħω = E` to `E₀₀ + k ħω = 2E₀₀ − E` term by term, which with equal weights is the
mirror-image rule.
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

/-! ### Helper lemmas -/

theorem huangRhys_neg (d : ℝ) : huangRhys (-d) = huangRhys d := by
  simp [huangRhys]

private lemma add_injective (E00 hw : ℝ) (hhw : hw ≠ 0) :
    Function.Injective (fun k : ℕ => E00 + k * hw) := by
  intro a b hab
  have : (a : ℝ) * hw = b * hw := by simpa using hab
  exact_mod_cast mul_right_cancel₀ hhw this

private lemma sub_injective (E00 hw : ℝ) (hhw : hw ≠ 0) :
    Function.Injective (fun k : ℕ => E00 - k * hw) := by
  intro a b hab
  have : (a : ℝ) * hw = b * hw := by simpa using hab
  exact_mod_cast mul_right_cancel₀ hhw this

theorem stickSpectrum_apply_of_injective (pos : ℕ → ℝ) (w : ℕ → ℝ)
    (hinj : Function.Injective pos) (j : ℕ) : stickSpectrum pos w (pos j) = w j := by
  unfold stickSpectrum
  simp_rw [hinj.eq_iff]
  exact tsum_ite_eq j w

theorem stickSpectrum_hasSum (pos : ℕ → ℝ) (w : ℕ → ℝ) {a : ℝ}
    (hinj : Function.Injective pos) (hw : HasSum w a) : HasSum (stickSpectrum pos w) a := by
  refine (hinj.hasSum_iff (fun E hE => ?_)).mp ?_
  · unfold stickSpectrum
    have : ∀ k, ¬ pos k = E := fun k hk => hE ⟨k, hk⟩
    simp [this]
  · have : stickSpectrum pos w ∘ pos = w :=
      funext fun j => stickSpectrum_apply_of_injective pos w hinj j
    rw [this]; exact hw

theorem stickSpectrum_reflect (E00 hw : ℝ) (w : ℕ → ℝ) (E : ℝ) :
    stickSpectrum (fun k => E00 - k * hw) w E =
      stickSpectrum (fun k => E00 + k * hw) w (2 * E00 - E) := by
  unfold stickSpectrum
  congr 1
  funext k
  have : (E00 - k * hw = E) ↔ (E00 + k * hw = 2 * E00 - E) := by
    constructor <;> intro h <;> linarith
  simp only [this]

/-- **Displacement symmetry.** `|⟨k|0′⟩|² = |⟨k′|0⟩|²`: Franck–Condon factors are even in `d`. -/
theorem fcFactor_neg (d : ℝ) (k : ℕ) : fcFactor (-d) k = fcFactor d k := by
  rw [fcFactor_eq_poisson, fcFactor_eq_poisson, huangRhys_neg]

/-- **Emission weights are Poisson with the same Huang–Rhys factor.** -/
theorem emission_fcFactor_eq_poisson (d : ℝ) (k : ℕ) :
    fcFactor (-d) k = Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  rw [fcFactor_eq_poisson, huangRhys_neg]

/-- **Emission Franck–Condon factors for any upper-state ground state.** A normalized state `ψ`
in the lower oscillator's number basis annihilated by the upper oscillator's lowering operator
(`lowerLowering (−d) ψ = 0`) has `|⟨k|ψ⟩|² = e^{−S} S^k/k!` with `S = d²/2`. -/
theorem emission_franckCondon (d : ℝ) (ψ : FormalFock Unit ℂ) (hVac : lowerLowering (-d) ψ = 0)
    (hNorm : HasSum (fun n : ℕ => ‖ψ.coeff (Finsupp.single () n)‖ ^ 2) 1) (k : ℕ) :
    ‖ψ.coeff (Finsupp.single () k)‖ ^ 2 =
      Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  rw [franckCondon (-d) ψ hVac hNorm k, huangRhys_neg]

/-- **Absorption line weights.** The line at `E₀₀ + k ħω` has weight `e^{−S} S^k/k!`. -/
theorem absorptionSpectrum_apply (E00 hw d : ℝ) (hhw : hw ≠ 0) (k : ℕ) :
    absorptionSpectrum E00 hw d (E00 + k * hw) =
      Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  rw [absorptionSpectrum, stickSpectrum_apply_of_injective _ _ (add_injective E00 hw hhw),
    fcFactor_eq_poisson]

/-- **Emission line weights.** The line at `E₀₀ − k ħω` has weight `e^{−S} S^k/k!`. -/
theorem emissionSpectrum_apply (E00 hw d : ℝ) (hhw : hw ≠ 0) (k : ℕ) :
    emissionSpectrum E00 hw d (E00 - k * hw) =
      Real.exp (-huangRhys d) * huangRhys d ^ k / k.factorial := by
  rw [emissionSpectrum, stickSpectrum_apply_of_injective _ _ (sub_injective E00 hw hhw),
    emission_fcFactor_eq_poisson]

/-- **Normalization of the absorption spectrum** (sum over all energies). -/
theorem absorptionSpectrum_hasSum_one (E00 hw d : ℝ) (hhw : hw ≠ 0) :
    HasSum (absorptionSpectrum E00 hw d) 1 := by
  exact stickSpectrum_hasSum _ _ (add_injective E00 hw hhw) (fcFactor_hasSum_one d)

/-- **Normalization of the emission spectrum** (sum over all energies). -/
theorem emissionSpectrum_hasSum_one (E00 hw d : ℝ) (hhw : hw ≠ 0) :
    HasSum (emissionSpectrum E00 hw d) 1 := by
  exact stickSpectrum_hasSum _ _ (sub_injective E00 hw hhw) (fcFactor_hasSum_one (-d))

/-- **Mirror-image rule.** The emission spectrum is the reflection of the absorption spectrum
about the 0–0 energy: `emission(E) = absorption(2E₀₀ − E)` for every energy `E`. -/
theorem mirrorImage (E00 hw d : ℝ) (E : ℝ) :
    emissionSpectrum E00 hw d E = absorptionSpectrum E00 hw d (2 * E00 - E) := by
  rw [emissionSpectrum, absorptionSpectrum, stickSpectrum_reflect]
  have hw : fcFactor (-d) = fcFactor d := funext fun k => fcFactor_neg d k
  rw [hw]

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
  rw [stickSpectrum_reflect]
  congr 1
  funext k
  rw [emission_franckCondon d ψe hVacE hNormE k, franckCondon d ψa hVacA hNormA k]

end Coelestis.Spectroscopy
