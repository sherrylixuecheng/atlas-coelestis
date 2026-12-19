import CoelestisStatements.Analytical.StrongAcidTitration

/-!
# Weak acid–strong base titration: exact charge balance and half-neutralization (AN-10 extension)

**Theory.** A weak monoprotic acid HA (analytical concentration `C_a`, dissociation constant
`K_a`) is titrated with a strong base at constant volume. With `h = [H⁺] = 10^{-pH}`, the mass
balance `[HA] + [A⁻] = C_a`, the acid equilibrium `h [A⁻] = K_a [HA]`, water autoionization
`h [OH⁻] = K_w` and electroneutrality `h + C_b = [A⁻] + [OH⁻]` give the exact inverse titration
curve

  `C_b(pH) = C_a K_a/(K_a + h) + K_w/h − h`,

i.e. the AN-10 strong-acid curve with `C_a` replaced by the dissociated amount `C_a K_a/(K_a + h)`.

What is *exactly* true about the textbook rule "pH = pK_a at half-neutralization":
* `C_b` is strictly increasing in pH, and `pH = pK_a` holds exactly at
  `C_b = C_a/2 + K_w/K_a − K_a`, not at `C_b = C_a/2`;
* at the true half-neutralization point `C_b = C_a/2` one has `pH = pK_a` if and only if
  `K_a² = K_w` (that is, `pK_a = pK_w/2`); otherwise the rule is only an approximation, accurate
  when `K_a` and `K_w/K_a` are small compared with `C_a`;
* Henderson–Hasselbalch holds exactly with the charge-balance corrections,
  `pH = pK_a + log₁₀([A⁻]/[HA])`, `[A⁻] = C_b + h − K_w/h`, `[HA] = C_a − [A⁻]`;
  the familiar `pH ≈ pK_a + log₁₀(C_b/(C_a − C_b))` is what remains after dropping `h − K_w/h`.

**Setting and assumptions.** Ideal dilute solution (concentrations stand for activities), no
dilution (constant volume, as in AN-10), `0 < K_a` (`hKa`), `0 ≤ K_w` (`hKw`), `0 ≤ C_a` (`hCa`;
`0 < C_a` for Henderson–Hasselbalch). Monoprotic acid, fully dissociated strong base.

**Version.** Exact charge balance at constant volume.

**Not covered.** Titrant dilution, activity corrections, polyprotic acids, the location of the
inflection point (not exactly at equivalence for a weak acid) and titration-error bounds for the
approximate rule.

**Proof sketch.** Solve the linear mass/equilibrium system for `[A⁻]`, `[HA]`. Each term of
`C_b(h)` is antitone in `h > 0` and `−h` is strictly decreasing; `h = 10^{-pH}` is strictly
decreasing. At `h = K_a` the dissociated amount is `C_a/2`. The ratio `[A⁻]/[HA]` equals `K_a/h`.

Catalogue: extension of AN-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Analytical

/-- `pK_a = −log₁₀ K_a`. -/
def weakAcidPKa (Ka : ℝ) : ℝ := -Real.logb 10 Ka

/-- Inverse titration curve of a weak acid with a strong base at constant volume: the AN-10
strong-acid curve with `C_a` replaced by the dissociated amount `C_a K_a/(K_a + h)`. -/
def weakTitrationBase (Ca Ka Kw p : ℝ) : ℝ :=
  strongTitrationBase (Ca * Ka / (Ka + titrationHydrogen p)) Kw p

/-- **Charge balance.** Mass balance, the acid equilibrium, water autoionization and
electroneutrality determine `[A⁻]`, `[HA]` and give `C_b = weakTitrationBase`. -/
theorem weakTitration_charge_balance {Ca Ka Kw Cb p HA A OH : ℝ} (hKa : 0 < Ka)
    (hMass : HA + A = Ca) (hAcid : titrationHydrogen p * A = Ka * HA)
    (hWater : titrationHydrogen p * OH = Kw) (hCharge : titrationHydrogen p + Cb = A + OH) :
    A = Ca * Ka / (Ka + titrationHydrogen p) ∧ HA = Ca * titrationHydrogen p / (Ka + titrationHydrogen p) ∧
      Cb = weakTitrationBase Ca Ka Kw p := by
  sorry

/-- **Monotonicity.** For `C_a ≥ 0`, `K_a > 0`, `K_w ≥ 0`, `C_b(pH)` is strictly increasing. -/
theorem weakTitrationBase_strictMono {Ca Ka Kw : ℝ} (hCa : 0 ≤ Ca) (hKa : 0 < Ka) (hKw : 0 ≤ Kw) :
    StrictMono (weakTitrationBase Ca Ka Kw) := by
  sorry

/-- **Where pH = pK_a exactly.** `pH = pK_a` if and only if `C_b = C_a/2 + K_w/K_a − K_a`. -/
theorem weakTitration_pKa_iff {Ca Ka Kw : ℝ} (hCa : 0 ≤ Ca) (hKa : 0 < Ka) (hKw : 0 ≤ Kw)
    (p : ℝ) :
    weakTitrationBase Ca Ka Kw p = Ca / 2 + Kw / Ka - Ka ↔ p = weakAcidPKa Ka := by
  sorry

/-- **Half-neutralization.** At `C_b = C_a/2` the rule `pH = pK_a` is exact if and only if
`K_a² = K_w`. -/
theorem weakTitration_half_neutralization {Ca Ka Kw p : ℝ} (hCa : 0 ≤ Ca) (hKa : 0 < Ka)
    (hKw : 0 ≤ Kw) (hHalf : weakTitrationBase Ca Ka Kw p = Ca / 2) :
    p = weakAcidPKa Ka ↔ Ka ^ 2 = Kw := by
  sorry

/-- **Exact Henderson–Hasselbalch.** For `C_a > 0`, with `[A⁻] = C_b + h − K_w/h` and
`[HA] = C_a − [A⁻]` read off the charge balance, `pH = pK_a + log₁₀([A⁻]/[HA])` exactly. -/
theorem weakTitration_henderson_hasselbalch {Ca Ka Kw : ℝ} (hCa : 0 < Ca) (hKa : 0 < Ka)
    (p : ℝ) :
    p = weakAcidPKa Ka + Real.logb 10
      ((weakTitrationBase Ca Ka Kw p + titrationHydrogen p - Kw / titrationHydrogen p) /
        (Ca - (weakTitrationBase Ca Ka Kw p + titrationHydrogen p - Kw / titrationHydrogen p))) := by
  sorry

end Coelestis.Analytical
