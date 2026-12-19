import Coelestis.Analytical.StrongAcidTitration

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

private lemma hyd_pos (p : ℝ) : 0 < titrationHydrogen p := by
  unfold titrationHydrogen; positivity

private lemma hyd_pKa {Ka : ℝ} (hKa : 0 < Ka) : titrationHydrogen (weakAcidPKa Ka) = Ka := by
  unfold titrationHydrogen weakAcidPKa
  rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hKa]

private lemma base_eq (Ca Ka Kw p : ℝ) :
    weakTitrationBase Ca Ka Kw p =
      Ca * Ka / (Ka + titrationHydrogen p) + Kw / titrationHydrogen p - titrationHydrogen p := rfl

/-- **Charge balance.** Mass balance, the acid equilibrium, water autoionization and
electroneutrality determine `[A⁻]`, `[HA]` and give `C_b = weakTitrationBase`. -/
theorem weakTitration_charge_balance {Ca Ka Kw Cb p HA A OH : ℝ} (hKa : 0 < Ka)
    (hMass : HA + A = Ca) (hAcid : titrationHydrogen p * A = Ka * HA)
    (hWater : titrationHydrogen p * OH = Kw) (hCharge : titrationHydrogen p + Cb = A + OH) :
    A = Ca * Ka / (Ka + titrationHydrogen p) ∧ HA = Ca * titrationHydrogen p / (Ka + titrationHydrogen p) ∧
      Cb = weakTitrationBase Ca Ka Kw p := by
  have hh := hyd_pos p
  set h := titrationHydrogen p
  have hs : 0 < Ka + h := by linarith
  have hA : A = Ca * Ka / (Ka + h) := by
    rw [eq_div_iff hs.ne']; rw [← hMass]; linarith
  have hOH : OH = Kw / h := by rw [eq_div_iff hh.ne']; linarith
  refine ⟨hA, ?_, ?_⟩
  · rw [eq_div_iff hs.ne']; rw [← hMass]; linarith
  · rw [base_eq, ← hA, ← hOH]; linarith

/-- **Monotonicity.** For `C_a ≥ 0`, `K_a > 0`, `K_w ≥ 0`, `C_b(pH)` is strictly increasing. -/
theorem weakTitrationBase_strictMono {Ca Ka Kw : ℝ} (hCa : 0 ≤ Ca) (hKa : 0 < Ka) (hKw : 0 ≤ Kw) :
    StrictMono (weakTitrationBase Ca Ka Kw) := by
  intro p q hpq
  have hp := hyd_pos p
  have hq := hyd_pos q
  have hlt : titrationHydrogen q < titrationHydrogen p := by
    unfold titrationHydrogen
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [base_eq, base_eq]
  have h1 : Ca * Ka / (Ka + titrationHydrogen p) ≤ Ca * Ka / (Ka + titrationHydrogen q) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h2 : Kw / titrationHydrogen p ≤ Kw / titrationHydrogen q :=
    div_le_div_of_nonneg_left hKw hq hlt.le
  linarith

/-- **Where pH = pK_a exactly.** `pH = pK_a` if and only if `C_b = C_a/2 + K_w/K_a − K_a`. -/
theorem weakTitration_pKa_iff {Ca Ka Kw : ℝ} (hCa : 0 ≤ Ca) (hKa : 0 < Ka) (hKw : 0 ≤ Kw)
    (p : ℝ) :
    weakTitrationBase Ca Ka Kw p = Ca / 2 + Kw / Ka - Ka ↔ p = weakAcidPKa Ka := by
  have hval : weakTitrationBase Ca Ka Kw (weakAcidPKa Ka) = Ca / 2 + Kw / Ka - Ka := by
    rw [base_eq, hyd_pKa hKa]
    field_simp
    ring
  rw [← hval]
  exact (weakTitrationBase_strictMono hCa hKa hKw).injective.eq_iff

/-- **Half-neutralization.** At `C_b = C_a/2` the rule `pH = pK_a` is exact if and only if
`K_a² = K_w`. -/
theorem weakTitration_half_neutralization {Ca Ka Kw p : ℝ} (hCa : 0 ≤ Ca) (hKa : 0 < Ka)
    (hKw : 0 ≤ Kw) (hHalf : weakTitrationBase Ca Ka Kw p = Ca / 2) :
    p = weakAcidPKa Ka ↔ Ka ^ 2 = Kw := by
  rw [← weakTitration_pKa_iff hCa hKa hKw, hHalf]
  constructor
  · intro h
    have : Kw / Ka = Ka := by linarith
    rw [div_eq_iff hKa.ne'] at this
    linarith [this]
  · intro h
    rw [← h]
    field_simp
    ring

/-- **Exact Henderson–Hasselbalch.** For `C_a > 0`, with `[A⁻] = C_b + h − K_w/h` and
`[HA] = C_a − [A⁻]` read off the charge balance, `pH = pK_a + log₁₀([A⁻]/[HA])` exactly. -/
theorem weakTitration_henderson_hasselbalch {Ca Ka Kw : ℝ} (hCa : 0 < Ca) (hKa : 0 < Ka)
    (p : ℝ) :
    p = weakAcidPKa Ka + Real.logb 10
      ((weakTitrationBase Ca Ka Kw p + titrationHydrogen p - Kw / titrationHydrogen p) /
        (Ca - (weakTitrationBase Ca Ka Kw p + titrationHydrogen p - Kw / titrationHydrogen p))) := by
  have hh := hyd_pos p
  have hratio : (weakTitrationBase Ca Ka Kw p + titrationHydrogen p - Kw / titrationHydrogen p) /
      (Ca - (weakTitrationBase Ca Ka Kw p + titrationHydrogen p - Kw / titrationHydrogen p)) =
      Ka / titrationHydrogen p := by
    rw [base_eq]
    have hs : 0 < Ka + titrationHydrogen p := by linarith
    have e1 : Ca * Ka / (Ka + titrationHydrogen p) + Kw / titrationHydrogen p -
        titrationHydrogen p + titrationHydrogen p - Kw / titrationHydrogen p =
        Ca * Ka / (Ka + titrationHydrogen p) := by ring
    rw [e1]
    have e2 : Ca - Ca * Ka / (Ka + titrationHydrogen p) =
        Ca * titrationHydrogen p / (Ka + titrationHydrogen p) := by
      field_simp; ring
    rw [e2, div_div_div_cancel_right₀ hs.ne', mul_div_mul_left _ _ hCa.ne']
  rw [hratio, Real.logb_div hKa.ne' hh.ne']
  unfold weakAcidPKa titrationHydrogen
  rw [Real.logb_rpow (by norm_num) (by norm_num)]
  ring

end Coelestis.Analytical
