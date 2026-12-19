import LandauDamping.Echo.ColumnSetup

/-!
# The gain tau-decay engine, part 1 (M011.h, M004.e, M005.b, M005.f)

The analytic heart: the gain `τ`-decay engine, the non-resonant small-time row
bound on `0 ≤ t ≤ 1`, and the resonant column majorants on `[τ,2τ]`
(including the gain-retaining large-`τ` branch).

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

As in `Echo/Row.lean` and `Echo/ColumnSetup.lean`, every bracket here carries its
velocity-frequency slot in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the
source's sup-normed `PDEGeometry.X d = Fin d → ℝ`.  Statements are verbatim modulo that
re-typing.  Lemma-name map:

| source | here |
|---|---|
| `sqrt_etaFreqSq_le_mixedBracket` + `rmag_modeVel` | `mul_latticeNorm_le_mixedBracket_onLine` |
| `sqrt_latticeFreqSq_le_mixedBracket` | `CylinderFourier.latticeNorm_le_mixedBracket` |
| `mixedFreqSq` / `etaFreqSq` / `latticeFreqSq` unfolding | `CylinderFourier.mixedBracket_sq` |

The `⟨t⟩ ≤ ⟨k, kt⟩` step inside `nonres_scalarTK_bound` is the one proof that read the bracket's
squared coordinate sum directly; it now goes through the algebraic handle
`mixedBracket_sq : ⟨k,η⟩² = 1 + |k|² + ‖η‖²` instead of unfolding `mixedFreqSq`.

**`FrequencyLine` reuse.**  The **gain** bracket `mixedBracket k.val (modeVel t k)` *is*
`AnalysisBase`'s on-line bracket `B(t,k) = mixedBracket k (t • latticeToEuclidean k)` (by `rfl`),
so `SourceNormalized/FrequencyLine`'s separation bound
`CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine : t·|k| ≤ B(t,k)` replaces the source's
two-step `sqrt_etaFreqSq_le_mixedBracket` + `rmag_modeVel` + `abs_of_nonneg ht0` at all four
velocity-slot lower bounds here (`echo_col_gain_le`, `resCol_gain_le`,
`resCol_gain_le_ksretain`, `nonres_scalarTK_bound`); it holds for every real `t`, so the sign
hypothesis is no longer used at those steps.  Every *other* bracket in this module is the
**drift** bracket `⟨k−ℓ, kt−ℓτ⟩`, which is not of the on-line form, and no
`mixedBracket_onLine_*` lemma is applied to it.

**Naming debt repaid on the way in.**  The source's `colMajorantNR` family
(`colMajorantNR`, `colMajorantNR_nonneg`, `continuous_colMajorantNR`,
`Sch_le_colMajorantNR`) is the majorant of the `t`-window `[τ,2τ]`, which is the **resonant**
column window, not a non-resonant one; the `NR` suffix was inverted.  Renamed here to
`colMajorantRes`, `colMajorantRes_nonneg`, `continuous_colMajorantRes`,
`Sch_le_colMajorantRes`.  The row family (`rowMajorantNR`, `nonres_row_bound*`) keeps its name:
its window `[0,t/2]` is genuinely non-resonant.  The `echoCol*` family keeps its name too --
"echo" is packet vocabulary; its interval `[2τ,∞)` is stated in each docstring.

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/GainDecay.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing and the
`…NR → …Res` rename above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Gain `τ`-decay engine (M011.h)

The gain-retaining column majorant `echoColMajorantG` keeps the antitone
Gevrey-radius *gain* factor `exp((λ(t) − λ(τ))·⟨k, kt⟩ˢ)` verbatim.  The
gain-dropped plan discarded exactly this factor and its `τ`-uniform integral
diverged (`~ ⟨τ⟩^{b+1}` at the resonance dip).  The lemmas here turn the gain
into an explicit `τ`-decaying majorant.

The *load-bearing* fact is `echo_col_gain_le`: on the far tail `2τ ≤ t` with
`t ≥ 1`, the gain is at most `exp(−G₁·tˢ/⟨τ⟩^a)` for a definite positive
`G₁ = (a·δ/4)·1/(2√2)`.  Its `τ`-eliminated corollary `echo_col_gain_le_dip`
(evaluated conceptually *at the dip* `t₀ = τ|ℓ|/|k|`, using `⟨τ⟩^a ≤ ⟨t⟩^a` on
`2τ ≤ t`) yields the pure `t`-power decay `exp(−G₁·2^{−a/2}·t^{s−a})` with
`s − a > 0` (`echo_sub_pos`); this is the tau-uniform ingredient M011.j evaluates
at the dip.  No integration happens here; only the domain `2τ ≤ t`, `t ≥ 1`. -/

/-- `⟨t⟩ = √(1 + t²) ≤ √2·t` for `t ≥ 1` (since `1 + t² ≤ 2t²`). -/
theorem jbr_le_sqrt_two_mul {t : ℝ} (ht : 1 ≤ t) : jbr t ≤ Real.sqrt 2 * t := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [jbr_real]
  have hrw : Real.sqrt 2 * t = Real.sqrt (2 * t ^ 2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq ht0]
  rw [hrw]
  exact Real.sqrt_le_sqrt (by nlinarith [ht, sq_nonneg (t - 1)])

/-- The gain `τ`-decay rate `G₁ = (a·δ/4)·1/(2√2)` (a definite positive real) of the column
**far tail** `t ∈ [2τ,∞)`; it is hard-keyed to that window through `echo_col_gain_le`, whose
proof uses `t − τ ≥ t/2`.  The bounded resonant window `[τ,2τ]` has its own rate
`resColGainRate`. -/
noncomputable def echoColGainRate (P : LDParameters d) : ℝ :=
  (P.a * P.delta / 4) * (1 / (2 * Real.sqrt 2))

theorem echoColGainRate_pos (P : LDParameters d) : 0 < echoColGainRate P := by
  unfold echoColGainRate
  have h2 : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  exact mul_pos (div_pos (mul_pos P.ha_lo P.hdelta) (by norm_num)) (div_pos one_pos h2)

/-- **`lemma_009` gain `τ`-decay engine (M011.h, load-bearing).**  On the column
far tail `2τ ≤ t` with `t ≥ 1`, the antitone gain is bounded by an explicit
`τ`-decaying majorant: `exp((λ(t) − λ(τ))·⟨k, kt⟩ˢ) ≤ exp(−G₁·tˢ/⟨τ⟩^a)`.
Route: the gain exponent is `−(λ(τ) − λ(t))·A^s` with `A := ⟨k, kt⟩`; combine
`lam_sub_ge_timegap_quarter` (`λ(τ)−λ(t) ≥ (aδ/4)(t−τ)/(⟨τ⟩^a⟨t⟩)`), `A ≥ |k|·t ≥ t`
(so `A^s ≥ t^s`, needs `0 ≤ s`), and `(t−τ)·2√2 ≥ ⟨t⟩` (from `t−τ ≥ t/2` and
`⟨t⟩ ≤ √2·t`), whence `(λ(τ)−λ(t))·A^s ≥ G₁·tˢ/⟨τ⟩^a`. -/
theorem echo_col_gain_le (P : LDParameters d) {s : ℝ} (hs0 : 0 ≤ s)
    {t τ : ℝ} (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτ2 : 2 * τ ≤ t) (k : Lat d) :
    Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
      ≤ Real.exp (-(echoColGainRate P) * t ^ s / jbr τ ^ P.a) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hτt : τ ≤ t := by linarith
  have htmτpos : (0 : ℝ) < t - τ := by linarith
  have hjτ : 0 < jbr τ := jbr_pos τ
  have hjt : 0 < jbr t := jbr_pos t
  have hjτa : 0 < jbr τ ^ P.a := Real.rpow_pos_of_pos hjτ _
  have hG0nn : 0 ≤ P.a * P.delta / 4 :=
    div_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (by norm_num)
  -- (iii) `A ≥ t` (velocity magnitude dominated by the bracket, `|k| ≥ 1`)
  have hAt : t ≤ mixedBracket k.val (modeVel t k) := by
    -- the gain bracket **is** `AnalysisBase`'s on-line bracket `B(t,k)`, so `FrequencyLine`'s
    -- separation bound `t·|k| ≤ B(t,k)` applies directly (no sign split on `t`).
    have h1 : t * rmag (kvec k) ≤ mixedBracket k.val (modeVel t k) := by
      rw [rmag_kvec_eq_latMag]
      exact CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine t k.val
    nlinarith [h1, mul_nonneg ht0 (show (0 : ℝ) ≤ rmag (kvec k) - 1 by
      linarith [one_le_rmag_kvec k])]
  have hAspow : t ^ s ≤ mixedBracket k.val (modeVel t k) ^ s :=
    Real.rpow_le_rpow ht0 hAt hs0
  have hts0 : 0 ≤ t ^ s := Real.rpow_nonneg ht0 s
  -- (ii) time-gap lower bound (cleared of denominators)
  have hgap := lam_sub_ge_timegap_quarter P ht hτ0 hτt
  have hgap' : (P.a * P.delta / 4) * (t - τ) / (jbr τ ^ P.a * jbr t)
      ≤ lam P τ - lam P t := hgap
  have hgap3 : (P.a * P.delta / 4) * (t - τ)
      ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) :=
    (div_le_iff₀ (mul_pos hjτa hjt)).mp hgap'
  have hLg0 : 0 ≤ lam P τ - lam P t := by
    nlinarith [hgap3, mul_pos hjτa hjt,
      mul_nonneg hG0nn (show (0 : ℝ) ≤ t - τ by linarith)]
  -- (iv) `⟨t⟩ ≤ (t−τ)·2√2`
  have d1 : jbr t ≤ (t - τ) * (2 * Real.sqrt 2) := by
    nlinarith [jbr_le_sqrt_two_mul ht,
      mul_nonneg (Real.sqrt_nonneg 2) (show (0 : ℝ) ≤ t - 2 * τ by linarith)]
  -- `G₁·2√2 ≤ (λ(τ)−λ(t))·⟨τ⟩^a·2√2`, cancelling the positive `(t−τ)`
  have hkey : P.a * P.delta / 4
      ≤ (lam P τ - lam P t) * jbr τ ^ P.a * (2 * Real.sqrt 2) := by
    have hcombine : (P.a * P.delta / 4) * (t - τ)
        ≤ ((lam P τ - lam P t) * jbr τ ^ P.a * (2 * Real.sqrt 2)) * (t - τ) := by
      calc (P.a * P.delta / 4) * (t - τ)
          ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) := hgap3
        _ ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * ((t - τ) * (2 * Real.sqrt 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left d1 hjτa.le) hLg0
        _ = ((lam P τ - lam P t) * jbr τ ^ P.a * (2 * Real.sqrt 2)) * (t - τ) := by ring
    exact le_of_mul_le_mul_right hcombine htmτpos
  rw [Real.exp_le_exp]
  set As := mixedBracket k.val (modeVel t k) ^ s with hAsdef
  -- multiply `hkey` by `t^s ≤ A^s`
  have hcoefnn : 0 ≤ (lam P τ - lam P t) * jbr τ ^ P.a * (2 * Real.sqrt 2) :=
    mul_nonneg (mul_nonneg hLg0 hjτa.le) (by positivity)
  have hdiamond : (P.a * P.delta / 4) * t ^ s
      ≤ (lam P τ - lam P t) * As * jbr τ ^ P.a * (2 * Real.sqrt 2) := by
    calc (P.a * P.delta / 4) * t ^ s
        ≤ ((lam P τ - lam P t) * jbr τ ^ P.a * (2 * Real.sqrt 2)) * t ^ s :=
          mul_le_mul_of_nonneg_right hkey hts0
      _ ≤ ((lam P τ - lam P t) * jbr τ ^ P.a * (2 * Real.sqrt 2)) * As :=
          mul_le_mul_of_nonneg_left hAspow hcoefnn
      _ = (lam P τ - lam P t) * As * jbr τ ^ P.a * (2 * Real.sqrt 2) := by ring
  have h2s2 : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have hmain : echoColGainRate P * t ^ s / jbr τ ^ P.a ≤ (lam P τ - lam P t) * As := by
    rw [div_le_iff₀ hjτa]
    unfold echoColGainRate
    have hfin : (P.a * P.delta / 4) * t ^ s / (2 * Real.sqrt 2)
        ≤ (lam P τ - lam P t) * As * jbr τ ^ P.a := (div_le_iff₀ h2s2).mpr hdiamond
    calc P.a * P.delta / 4 * (1 / (2 * Real.sqrt 2)) * t ^ s
        = (P.a * P.delta / 4) * t ^ s / (2 * Real.sqrt 2) := by ring
      _ ≤ (lam P τ - lam P t) * As * jbr τ ^ P.a := hfin
  have e1 : (lam P t - lam P τ) * As = -((lam P τ - lam P t) * As) := by ring
  have e2 : -(echoColGainRate P) * t ^ s / jbr τ ^ P.a
      = -(echoColGainRate P * t ^ s / jbr τ ^ P.a) := by ring
  rw [e1, e2]
  exact neg_le_neg hmain

/-- The resonant *column* gain `τ`-decay rate on the bounded window `[τ,2τ]`:
`G_col,nr = (a·δ/4)/(2√2)^{a+1}` (a definite positive real, the window analog of
`echoColGainRate`, which is hard-keyed to the far tail `2τ ≤ t`). -/
noncomputable def resColGainRate (P : LDParameters d) : ℝ :=
  (P.a * P.delta / 4) / (2 * Real.sqrt 2) ^ (P.a + 1)

theorem resColGainRate_pos (P : LDParameters d) : 0 < resColGainRate P := by
  unfold resColGainRate
  have hR : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  exact div_pos (div_pos (mul_pos P.ha_lo P.hdelta) (by norm_num))
    (Real.rpow_pos_of_pos hR _)

/-- **`lemma_003` gain `τ`-decay engine on the resonant window `[τ,2τ]`.**
The complementary-window analog of `echo_col_gain_le` (which is valid only on the
far tail `2τ ≤ t`).  On `τ ≤ t ≤ 2τ` with `t ≥ 1`, the antitone gain is bounded by
an explicit `τ`-decaying majorant:
`exp((λ(t)−λ(τ))·⟨k,kt⟩ˢ) ≤ exp(−G·(t−τ)·τ^{s−a−1})`.
Route: the gain exponent is `−(λ(τ)−λ(t))·A^s` with `A := ⟨k,kt⟩`; combine
`lam_sub_ge_timegap_quarter` (`λ(τ)−λ(t) ≥ (aδ/4)(t−τ)/(⟨τ⟩^a⟨t⟩)`), `A^s ≥ tˢ ≥ τˢ`
(needs `0 ≤ s`, `|k| ≥ 1`), and the *window* bounds `⟨t⟩ ≤ 2√2·τ` and
`⟨τ⟩ ≤ ⟨t⟩ ≤ 2√2·τ` (from `t ≤ 2τ`), whence `⟨τ⟩^a·⟨t⟩ ≤ (2√2)^{a+1}·τ^{a+1}`.
Purely pointwise — no integration.  Feeds the near-dip region of `M005.i`. -/
theorem resCol_gain_le (P : LDParameters d) {s : ℝ} (hs0 : 0 ≤ s)
    {t τ : ℝ} (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (ht2 : t ≤ 2 * τ) (k : Lat d) :
    Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
      ≤ Real.exp (-(resColGainRate P) * (t - τ) * τ ^ (s - P.a - 1)) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hτpos : (0 : ℝ) < τ := by linarith
  have htmτ : (0 : ℝ) ≤ t - τ := by linarith
  have hjτ : 0 < jbr τ := jbr_pos τ
  have hjt : 0 < jbr t := jbr_pos t
  have hjτa : 0 < jbr τ ^ P.a := Real.rpow_pos_of_pos hjτ _
  have hDpos : 0 < jbr τ ^ P.a * jbr t := mul_pos hjτa hjt
  have hG0 : 0 ≤ P.a * P.delta / 4 :=
    div_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (by norm_num)
  have hR2pos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have hRcp1 : 0 < (2 * Real.sqrt 2) ^ (P.a + 1) := Real.rpow_pos_of_pos hR2pos _
  -- fold the bracket amplitude `A := ⟨k, kt⟩`
  set A := mixedBracket k.val (modeVel t k) with hAdef
  -- `t ≤ A` (velocity magnitude dominated by the bracket, `|k| ≥ 1`)
  have hAt : t ≤ A := by
    -- on-line bracket: `FrequencyLine.mul_latticeNorm_le_mixedBracket_onLine` gives `t·|k| ≤ A`
    have h1 : t * rmag (kvec k) ≤ A := by
      rw [hAdef, rmag_kvec_eq_latMag]
      exact CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine t k.val
    nlinarith [h1, mul_nonneg ht0
      (show (0 : ℝ) ≤ rmag (kvec k) - 1 by linarith [one_le_rmag_kvec k])]
  have hAspow : τ ^ s ≤ A ^ s := Real.rpow_le_rpow hτ0 (le_trans hτt hAt) hs0
  -- time-gap lower bound, cleared of the denominator
  have hgap := lam_sub_ge_timegap_quarter P ht hτ0 hτt
  have hgap3 : (P.a * P.delta / 4) * (t - τ)
      ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) := (div_le_iff₀ hDpos).mp hgap
  have hLD0 : 0 ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) :=
    le_trans (mul_nonneg hG0 htmτ) hgap3
  have hL0 : 0 ≤ lam P τ - lam P t :=
    le_of_mul_le_mul_right (by simpa using hLD0) hDpos
  -- window bounds `⟨t⟩, ⟨τ⟩ ≤ 2√2·τ`
  have hjtR : jbr t ≤ (2 * Real.sqrt 2) * τ := by
    calc jbr t ≤ Real.sqrt 2 * t := jbr_le_sqrt_two_mul ht
      _ ≤ Real.sqrt 2 * (2 * τ) := mul_le_mul_of_nonneg_left ht2 (Real.sqrt_nonneg 2)
      _ = (2 * Real.sqrt 2) * τ := by ring
  have hjmono : jbr τ ≤ jbr t := by
    rw [jbr_real τ, jbr_real t]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ0, hτt])
  have hjτR : jbr τ ≤ (2 * Real.sqrt 2) * τ := le_trans hjmono hjtR
  have hR2τ0 : 0 ≤ (2 * Real.sqrt 2) * τ := mul_nonneg hR2pos.le hτpos.le
  -- `D = ⟨τ⟩^a·⟨t⟩ ≤ (2√2)^{a+1}·τ^{a+1}`
  have hDle : jbr τ ^ P.a * jbr t
      ≤ (2 * Real.sqrt 2) ^ (P.a + 1) * τ ^ (P.a + 1) := by
    calc jbr τ ^ P.a * jbr t
        ≤ ((2 * Real.sqrt 2) * τ) ^ P.a * ((2 * Real.sqrt 2) * τ) :=
          mul_le_mul (Real.rpow_le_rpow hjτ.le hjτR P.ha_lo.le) hjtR hjt.le
            (Real.rpow_nonneg hR2τ0 _)
      _ = ((2 * Real.sqrt 2) ^ P.a * τ ^ P.a) * ((2 * Real.sqrt 2) * τ) := by
          rw [Real.mul_rpow hR2pos.le hτpos.le]
      _ = ((2 * Real.sqrt 2) ^ P.a * (2 * Real.sqrt 2)) * (τ ^ P.a * τ) := by ring
      _ = (2 * Real.sqrt 2) ^ (P.a + 1) * τ ^ (P.a + 1) := by
          rw [Real.rpow_add hR2pos, Real.rpow_add hτpos, Real.rpow_one, Real.rpow_one]
  -- `rate·(2√2)^{a+1} = a·δ/4`  and  `τ^{s−a−1}·τ^{a+1} = τˢ`
  have hrateRc : resColGainRate P * (2 * Real.sqrt 2) ^ (P.a + 1)
      = P.a * P.delta / 4 := by
    unfold resColGainRate
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (ne_of_gt hRcp1), mul_one]
  have hτpow : τ ^ (s - P.a - 1) * τ ^ (P.a + 1) = τ ^ s := by
    rw [← Real.rpow_add hτpos]; congr 1; ring
  -- assemble the pointwise inequality
  rw [Real.exp_le_exp]
  have hRD : resColGainRate P * τ ^ (s - P.a - 1) * (jbr τ ^ P.a * jbr t)
      ≤ (P.a * P.delta / 4) * τ ^ s := by
    have hrate0 : 0 ≤ resColGainRate P := (resColGainRate_pos P).le
    have hτsa0 : 0 ≤ τ ^ (s - P.a - 1) := Real.rpow_nonneg hτpos.le _
    calc resColGainRate P * τ ^ (s - P.a - 1) * (jbr τ ^ P.a * jbr t)
        ≤ resColGainRate P * τ ^ (s - P.a - 1)
            * ((2 * Real.sqrt 2) ^ (P.a + 1) * τ ^ (P.a + 1)) :=
          mul_le_mul_of_nonneg_left hDle (mul_nonneg hrate0 hτsa0)
      _ = (resColGainRate P * (2 * Real.sqrt 2) ^ (P.a + 1))
            * (τ ^ (s - P.a - 1) * τ ^ (P.a + 1)) := by ring
      _ = (P.a * P.delta / 4) * τ ^ s := by rw [hrateRc, hτpow]
  have hmain : resColGainRate P * (t - τ) * τ ^ (s - P.a - 1)
      ≤ (lam P τ - lam P t) * A ^ s := by
    have hfin : (resColGainRate P * (t - τ) * τ ^ (s - P.a - 1))
          * (jbr τ ^ P.a * jbr t)
        ≤ ((lam P τ - lam P t) * A ^ s) * (jbr τ ^ P.a * jbr t) := by
      calc (resColGainRate P * (t - τ) * τ ^ (s - P.a - 1))
            * (jbr τ ^ P.a * jbr t)
          = (t - τ)
              * (resColGainRate P * τ ^ (s - P.a - 1) * (jbr τ ^ P.a * jbr t)) := by
            ring
        _ ≤ (t - τ) * ((P.a * P.delta / 4) * τ ^ s) :=
            mul_le_mul_of_nonneg_left hRD htmτ
        _ = ((P.a * P.delta / 4) * (t - τ)) * τ ^ s := by ring
        _ ≤ ((lam P τ - lam P t) * (jbr τ ^ P.a * jbr t)) * τ ^ s :=
            mul_le_mul_of_nonneg_right hgap3 (Real.rpow_nonneg hτpos.le _)
        _ = ((lam P τ - lam P t) * τ ^ s) * (jbr τ ^ P.a * jbr t) := by ring
        _ ≤ ((lam P τ - lam P t) * A ^ s) * (jbr τ ^ P.a * jbr t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAspow hL0) hDpos.le
    exact le_of_mul_le_mul_right hfin hDpos
  have e1 : (lam P t - lam P τ) * A ^ s = -((lam P τ - lam P t) * A ^ s) := by ring
  have e2 : -(resColGainRate P) * (t - τ) * τ ^ (s - P.a - 1)
      = -(resColGainRate P * (t - τ) * τ ^ (s - P.a - 1)) := by ring
  rw [e1, e2]
  exact neg_le_neg hmain

/-- **`|k|ˢ`-retaining variant of `resCol_gain_le` (M005.p).**
Identical window gain engine to `resCol_gain_le`, but *does not drop* the
`|k|ˢ` factor: instead of bounding the bracket amplitude `A := ⟨k,kt⟩` below by
`t` (losing `|k|`), we bound `A ≥ |kt| = t·|k|`, giving
`Aˢ ≥ (t·|k|)ˢ = tˢ·|k|ˢ ≥ τˢ·|k|ˢ`.  The identical `D`-clearing tail then
carries the extra `|k|ˢ = rmag (kvec k)ˢ` factor verbatim:
`exp((λ(t)−λ(τ))·⟨k,kt⟩ˢ) ≤ exp(−G·(t−τ)·|k|ˢ·τ^{s−a−1})`.
Kept alongside `resCol_gain_le` (not a modification): the non-parallel side
and the M005.g route still consume the `|k|`-dropped form; the near-parallel
large-`|k|` dip family needs the retained `|k|ˢ` to make the coupled bound
(M005.r) converge.  Only `0 ≤ s` is needed (no `s ≤ 1`). -/
theorem resCol_gain_le_ksretain (P : LDParameters d) {s : ℝ} (hs0 : 0 ≤ s)
    {t τ : ℝ} (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (ht2 : t ≤ 2 * τ) (k : Lat d) :
    Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
      ≤ Real.exp (-(resColGainRate P) * (t - τ) * rmag (kvec k) ^ s
          * τ ^ (s - P.a - 1)) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hτpos : (0 : ℝ) < τ := by linarith
  have htmτ : (0 : ℝ) ≤ t - τ := by linarith
  have hjτ : 0 < jbr τ := jbr_pos τ
  have hjt : 0 < jbr t := jbr_pos t
  have hjτa : 0 < jbr τ ^ P.a := Real.rpow_pos_of_pos hjτ _
  have hDpos : 0 < jbr τ ^ P.a * jbr t := mul_pos hjτa hjt
  have hG0 : 0 ≤ P.a * P.delta / 4 :=
    div_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (by norm_num)
  have hR2pos : (0 : ℝ) < 2 * Real.sqrt 2 := by positivity
  have hRcp1 : 0 < (2 * Real.sqrt 2) ^ (P.a + 1) := Real.rpow_pos_of_pos hR2pos _
  -- fold the bracket amplitude `A := ⟨k, kt⟩`
  set A := mixedBracket k.val (modeVel t k) with hAdef
  have hkmag0 : (0 : ℝ) ≤ rmag (kvec k) := le_trans zero_le_one (one_le_rmag_kvec k)
  -- fold the retained factor `K := |k|ˢ`
  set K := rmag (kvec k) ^ s with hKdef
  have hK0 : 0 ≤ K := Real.rpow_nonneg hkmag0 s
  -- `t·|k| = |kt| ≤ A` (full velocity magnitude, keeping `|k|`)
  have hAtk : t * rmag (kvec k) ≤ A := by
    -- on-line bracket: this is `FrequencyLine.mul_latticeNorm_le_mixedBracket_onLine` verbatim
    rw [hAdef, rmag_kvec_eq_latMag]
    exact CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine t k.val
  -- `τˢ·|k|ˢ ≤ Aˢ` (needs `0 ≤ s`, `τ ≤ t`)
  have hAspow2 : τ ^ s * K ≤ A ^ s := by
    have htk0 : (0 : ℝ) ≤ t * rmag (kvec k) := mul_nonneg ht0 hkmag0
    calc τ ^ s * K
        ≤ t ^ s * K :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ0 hτt hs0) hK0
      _ = (t * rmag (kvec k)) ^ s := by rw [hKdef, Real.mul_rpow ht0 hkmag0]
      _ ≤ A ^ s := Real.rpow_le_rpow htk0 hAtk hs0
  -- time-gap lower bound, cleared of the denominator
  have hgap := lam_sub_ge_timegap_quarter P ht hτ0 hτt
  have hgap3 : (P.a * P.delta / 4) * (t - τ)
      ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) := (div_le_iff₀ hDpos).mp hgap
  have hLD0 : 0 ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) :=
    le_trans (mul_nonneg hG0 htmτ) hgap3
  have hL0 : 0 ≤ lam P τ - lam P t :=
    le_of_mul_le_mul_right (by simpa using hLD0) hDpos
  -- window bounds `⟨t⟩, ⟨τ⟩ ≤ 2√2·τ`
  have hjtR : jbr t ≤ (2 * Real.sqrt 2) * τ := by
    calc jbr t ≤ Real.sqrt 2 * t := jbr_le_sqrt_two_mul ht
      _ ≤ Real.sqrt 2 * (2 * τ) := mul_le_mul_of_nonneg_left ht2 (Real.sqrt_nonneg 2)
      _ = (2 * Real.sqrt 2) * τ := by ring
  have hjmono : jbr τ ≤ jbr t := by
    rw [jbr_real τ, jbr_real t]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ0, hτt])
  have hjτR : jbr τ ≤ (2 * Real.sqrt 2) * τ := le_trans hjmono hjtR
  have hR2τ0 : 0 ≤ (2 * Real.sqrt 2) * τ := mul_nonneg hR2pos.le hτpos.le
  -- `D = ⟨τ⟩^a·⟨t⟩ ≤ (2√2)^{a+1}·τ^{a+1}`
  have hDle : jbr τ ^ P.a * jbr t
      ≤ (2 * Real.sqrt 2) ^ (P.a + 1) * τ ^ (P.a + 1) := by
    calc jbr τ ^ P.a * jbr t
        ≤ ((2 * Real.sqrt 2) * τ) ^ P.a * ((2 * Real.sqrt 2) * τ) :=
          mul_le_mul (Real.rpow_le_rpow hjτ.le hjτR P.ha_lo.le) hjtR hjt.le
            (Real.rpow_nonneg hR2τ0 _)
      _ = ((2 * Real.sqrt 2) ^ P.a * τ ^ P.a) * ((2 * Real.sqrt 2) * τ) := by
          rw [Real.mul_rpow hR2pos.le hτpos.le]
      _ = ((2 * Real.sqrt 2) ^ P.a * (2 * Real.sqrt 2)) * (τ ^ P.a * τ) := by ring
      _ = (2 * Real.sqrt 2) ^ (P.a + 1) * τ ^ (P.a + 1) := by
          rw [Real.rpow_add hR2pos, Real.rpow_add hτpos, Real.rpow_one, Real.rpow_one]
  -- `rate·(2√2)^{a+1} = a·δ/4`  and  `τ^{s−a−1}·τ^{a+1} = τˢ`
  have hrateRc : resColGainRate P * (2 * Real.sqrt 2) ^ (P.a + 1)
      = P.a * P.delta / 4 := by
    unfold resColGainRate
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self (ne_of_gt hRcp1), mul_one]
  have hτpow : τ ^ (s - P.a - 1) * τ ^ (P.a + 1) = τ ^ s := by
    rw [← Real.rpow_add hτpos]; congr 1; ring
  -- assemble the pointwise inequality
  rw [Real.exp_le_exp]
  have hRD : resColGainRate P * τ ^ (s - P.a - 1) * (jbr τ ^ P.a * jbr t)
      ≤ (P.a * P.delta / 4) * τ ^ s := by
    have hrate0 : 0 ≤ resColGainRate P := (resColGainRate_pos P).le
    have hτsa0 : 0 ≤ τ ^ (s - P.a - 1) := Real.rpow_nonneg hτpos.le _
    calc resColGainRate P * τ ^ (s - P.a - 1) * (jbr τ ^ P.a * jbr t)
        ≤ resColGainRate P * τ ^ (s - P.a - 1)
            * ((2 * Real.sqrt 2) ^ (P.a + 1) * τ ^ (P.a + 1)) :=
          mul_le_mul_of_nonneg_left hDle (mul_nonneg hrate0 hτsa0)
      _ = (resColGainRate P * (2 * Real.sqrt 2) ^ (P.a + 1))
            * (τ ^ (s - P.a - 1) * τ ^ (P.a + 1)) := by ring
      _ = (P.a * P.delta / 4) * τ ^ s := by rw [hrateRc, hτpow]
  have hmain : resColGainRate P * (t - τ) * K * τ ^ (s - P.a - 1)
      ≤ (lam P τ - lam P t) * A ^ s := by
    have hfin : (resColGainRate P * (t - τ) * K * τ ^ (s - P.a - 1))
          * (jbr τ ^ P.a * jbr t)
        ≤ ((lam P τ - lam P t) * A ^ s) * (jbr τ ^ P.a * jbr t) := by
      calc (resColGainRate P * (t - τ) * K * τ ^ (s - P.a - 1))
            * (jbr τ ^ P.a * jbr t)
          = ((t - τ) * K)
              * (resColGainRate P * τ ^ (s - P.a - 1) * (jbr τ ^ P.a * jbr t)) := by
            ring
        _ ≤ ((t - τ) * K) * ((P.a * P.delta / 4) * τ ^ s) :=
            mul_le_mul_of_nonneg_left hRD (mul_nonneg htmτ hK0)
        _ = ((P.a * P.delta / 4) * (t - τ)) * (τ ^ s * K) := by ring
        _ ≤ ((lam P τ - lam P t) * (jbr τ ^ P.a * jbr t)) * (τ ^ s * K) :=
            mul_le_mul_of_nonneg_right hgap3
              (mul_nonneg (Real.rpow_nonneg hτpos.le _) hK0)
        _ = ((lam P τ - lam P t) * (τ ^ s * K)) * (jbr τ ^ P.a * jbr t) := by ring
        _ ≤ ((lam P τ - lam P t) * A ^ s) * (jbr τ ^ P.a * jbr t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAspow2 hL0) hDpos.le
    exact le_of_mul_le_mul_right hfin hDpos
  have e1 : (lam P t - lam P τ) * A ^ s = -((lam P τ - lam P t) * A ^ s) := by ring
  have e2 : -(resColGainRate P) * (t - τ) * K * τ ^ (s - P.a - 1)
      = -(resColGainRate P * (t - τ) * K * τ ^ (s - P.a - 1)) := by ring
  rw [e1, e2]
  exact neg_le_neg hmain

/-- The non-resonant gain `⟨t⟩`-decay rate `G_nr = a·δ/(8√2)` (a definite positive
real, parallel to `echoColGainRate`).  Kept λ-free/explicit so the M004.b/M004.c
consumers can bind it. -/
noncomputable def nonResGainRate (P : LDParameters d) : ℝ :=
  P.a * P.delta / (8 * Real.sqrt 2)

theorem nonResGainRate_pos (P : LDParameters d) : 0 < nonResGainRate P := by
  unfold nonResGainRate
  have h2 : (0 : ℝ) < 8 * Real.sqrt 2 := by positivity
  exact div_pos (mul_pos P.ha_lo P.hdelta) h2

/-- **Step-2 scalar gain → `⟨t⟩`-decay conversion (non-resonant window, `t ≥ 1`).**
On `0 ≤ τ ≤ t/2` with `t ≥ 1`, the (nonpositive) gain exponent `(λ(t)−λ(τ))·A`
is bounded above by `−G_nr·⟨t⟩^{−a}·A` for any `A ≥ 0`.  Route: the time-gap lower
bound `lam_sub_ge_timegap_quarter` gives `λ(τ)−λ(t) ≥ (aδ/4)(t−τ)/(⟨τ⟩^a⟨t⟩)`; on
`τ ≤ t/2` we have `t−τ ≥ t/2`, `⟨τ⟩^a ≤ ⟨t⟩^a` (monotonicity), and `t/⟨t⟩ ≥ 1/√2`
(`jbr_le_sqrt_two_mul`), whence `λ(τ)−λ(t) ≥ G_nr·⟨t⟩^{−a}`; multiply by `A ≥ 0`
and apply `Real.exp_le_exp`.  Sign: `(lam P t − lam P τ) = −(λ(τ)−λ(t)) ≤ −G_nr·⟨t⟩^{−a}`. -/
theorem nonres_gain_le (P : LDParameters d) {t τ : ℝ}
    (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ t / 2) {A : ℝ} (hA : 0 ≤ A) :
    Real.exp ((lam P t - lam P τ) * A)
      ≤ Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a) * A) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hτt : τ ≤ t := by linarith
  have ha0 : 0 ≤ P.a := P.ha_lo.le
  have hjτ : 0 < jbr τ := jbr_pos τ
  have hjt : 0 < jbr t := jbr_pos t
  have hjτa : 0 < jbr τ ^ P.a := Real.rpow_pos_of_pos hjτ _
  have hjta : 0 < jbr t ^ P.a := Real.rpow_pos_of_pos hjt _
  have hG0nn : 0 ≤ P.a * P.delta / 4 :=
    div_nonneg (mul_nonneg ha0 P.hdelta.le) (by norm_num)
  -- monotonicity `⟨τ⟩ ≤ ⟨t⟩` hence `⟨τ⟩^a ≤ ⟨t⟩^a`
  have hjbr_mono : jbr τ ≤ jbr t := by
    rw [jbr_real τ, jbr_real t]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ0, hτt])
  have hmono : jbr τ ^ P.a ≤ jbr t ^ P.a :=
    Real.rpow_le_rpow hjτ.le hjbr_mono ha0
  -- `⟨t⟩ ≤ √2·t`
  have hsqrt2 : jbr t ≤ Real.sqrt 2 * t := jbr_le_sqrt_two_mul ht
  -- time-gap lower bound (cleared to product form)
  have hgap : (P.a * P.delta / 4) * (t - τ) / (jbr τ ^ P.a * jbr t)
      ≤ lam P τ - lam P t := lam_sub_ge_timegap_quarter P ht hτ0 hτt
  -- **key scalar bound** `G_nr·⟨t⟩^{−a} ≤ λ(τ)−λ(t)`
  have hmain : nonResGainRate P * jbr t ^ (-P.a) ≤ lam P τ - lam P t := by
    have hgap_prod : (P.a * P.delta / 4) * (t - τ)
        ≤ (lam P τ - lam P t) * (jbr τ ^ P.a * jbr t) :=
      (div_le_iff₀ (mul_pos hjτa hjt)).mp hgap
    have hnum : 0 ≤ (P.a * P.delta / 4) * (t - τ) :=
      mul_nonneg hG0nn (by linarith)
    have hq0 : 0 ≤ lam P τ - lam P t := by
      nlinarith [hgap_prod, hnum, mul_pos hjτa hjt]
    have hhalf : (P.a * P.delta / 4) * (t / 2) ≤ (P.a * P.delta / 4) * (t - τ) :=
      mul_le_mul_of_nonneg_left (by linarith) hG0nn
    have F1 : P.a * P.delta * t
        ≤ 8 * ((lam P τ - lam P t) * (jbr τ ^ P.a * jbr t)) := by
      nlinarith [hgap_prod, hhalf]
    have c1 : 8 * ((lam P τ - lam P t) * (jbr τ ^ P.a * jbr t))
        ≤ 8 * ((lam P τ - lam P t) * (jbr t ^ P.a * jbr t)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
      apply mul_le_mul_of_nonneg_left _ hq0
      exact mul_le_mul_of_nonneg_right hmono hjt.le
    have c2 : 8 * ((lam P τ - lam P t) * (jbr t ^ P.a * jbr t))
        ≤ 8 * ((lam P τ - lam P t) * (jbr t ^ P.a * (Real.sqrt 2 * t))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
      apply mul_le_mul_of_nonneg_left _ hq0
      exact mul_le_mul_of_nonneg_left hsqrt2 hjta.le
    have step : P.a * P.delta * t
        ≤ 8 * ((lam P τ - lam P t) * (jbr t ^ P.a * (Real.sqrt 2 * t))) :=
      le_trans F1 (le_trans c1 c2)
    have ht' : (0 : ℝ) < t := by linarith
    have hpoly : P.a * P.delta
        ≤ (lam P τ - lam P t) * jbr t ^ P.a * (8 * Real.sqrt 2) := by
      have hrw : 8 * ((lam P τ - lam P t) * (jbr t ^ P.a * (Real.sqrt 2 * t)))
          = ((lam P τ - lam P t) * jbr t ^ P.a * (8 * Real.sqrt 2)) * t := by ring
      have hrw2 : P.a * P.delta * t = (P.a * P.delta) * t := by ring
      rw [hrw, hrw2] at step
      exact le_of_mul_le_mul_right step ht'
    have h8s2 : (0 : ℝ) < 8 * Real.sqrt 2 := by positivity
    rw [Real.rpow_neg hjt.le]
    unfold nonResGainRate
    rw [inv_eq_one_div, mul_one_div, div_div, div_le_iff₀ (mul_pos h8s2 hjta)]
    nlinarith [hpoly]
  -- assemble the exponential inequality
  rw [Real.exp_le_exp]
  have e1 : (lam P t - lam P τ) * A = -((lam P τ - lam P t) * A) := by ring
  have e2 : -(nonResGainRate P) * jbr t ^ (-P.a) * A
      = -(nonResGainRate P * jbr t ^ (-P.a) * A) := by ring
  rw [e1, e2]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hmain hA)

/-- **(M004.b) Non-resonant per-`(t,k,ℓ)` integral domination (`t ≥ 1`).**  On the
non-resonant `τ`-window `[0, t/2]`, the per-fiber `lintegral` of the concrete kernel
is bounded by `ofReal` of `(t/2)·` a **`τ`-independent** real dominator.  Route:
pointwise on `τ ∈ [0,t/2]`,
`Sch ≤ ⟨t⟩^b · (|k|/|ℓ|) · t · exp(-(c·λ_∞)·|k−ℓ|ˢ) · exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ)` via
(i) `⟨t⟩^b/⟨τ⟩^b ≤ ⟨t⟩^b` (drop `⟨τ⟩^b ≥ 1`, `one_le_jbr` + `div_le_self`; the
non-resonant window forbids the `2^b` route, cf. `rowMajorant`), (ii)
`amp k ℓ ≤ |k|/|ℓ|` (`amp_le_ratio`), (iii) `t − τ ≤ t` (`τ ≥ 0`), (iv) lower the
drift rate to `λ_∞` (`exp_neg_lam_le_lamInf`) then drop the velocity slot
`|k−ℓ| ≤ ⟨k−ℓ, kt−ℓτ⟩` (`latticeNorm_le_mixedBracket`, `^s`); then convert
the gain by `nonres_gain_le` (M004.a) with `A := ⟨k, kt⟩ˢ ≥ 0`, giving a fully
`τ`-independent dominator `D`.  The `τ`-integral of the constant `D` over `[0,t/2]`
is `(t/2)·D` (`setLIntegral_const`, `Real.volume_Icc`). -/
theorem nonResRow_integrand_le (P : LDParameters d) {s c t : ℝ} (hc : 0 < c) (hs : 0 < s)
    (ht : 1 ≤ t) (k ℓ : Lat d) :
    ∫⁻ τ in Set.Icc 0 (t / 2), kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal ((t / 2) * (jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * t
          * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
          * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
              * mixedBracket k.val (modeVel t k) ^ s))) := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  set D : ℝ := jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * t
      * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
      * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
          * mixedBracket k.val (modeVel t k) ^ s) with hD
  -- nonnegativity of the `τ`-independent dominator `D`
  have hg2nn : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  have hjt0 : (0 : ℝ) ≤ jbr t ^ P.b := Real.rpow_nonneg (jbr_pos t).le _
  have hDnn : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hjt0 hg2nn) ht0)
      (Real.exp_pos _).le) (Real.exp_pos _).le
  -- pointwise domination on the non-resonant window `[0, t/2]`
  have hpt : ∀ τ ∈ Set.Icc (0 : ℝ) (t / 2), Sch P s c t τ k ℓ ≤ D := by
    intro τ hτ
    obtain ⟨hτ0, hτ2⟩ := hτ
    have hτt : τ ≤ t := by linarith
    rw [hD]
    unfold Sch
    rw [if_pos hτt]
    set MB := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
    set MB2 := mixedBracket k.val (modeVel t k) with hMB2
    have hMBnn : 0 ≤ MB ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
    have hMB2nn : 0 ≤ MB2 ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
    have hjτ1 : (1 : ℝ) ≤ jbr τ ^ P.b := by
      calc (1 : ℝ) = 1 ^ P.b := (Real.one_rpow _).symm
        _ ≤ jbr τ ^ P.b := Real.rpow_le_rpow (by norm_num) (one_le_jbr τ) hb0
    -- (i) time-weight ratio `⟨t⟩^b/⟨τ⟩^b ≤ ⟨t⟩^b`
    have h1 : jbr t ^ P.b / jbr τ ^ P.b ≤ jbr t ^ P.b := div_le_self hjt0 hjτ1
    -- (ii) amplitude
    have h2 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
    -- (iii) drift `t − τ ≤ t`
    have h3 : t - τ ≤ t := by linarith
    -- (iv) decay: lower rate to `λ_∞`, then drop the velocity slot `|k−ℓ| ≤ MB`
    have hlat : latMag (k.val - ℓ.val) ≤ MB :=
      latticeNorm_le_mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ)
    have hlatpow : latMag (k.val - ℓ.val) ^ s ≤ MB ^ s :=
      Real.rpow_le_rpow (latMag_nonneg _) hlat hs.le
    have hβ : 0 ≤ c * P.lamInf := (mul_pos hc (lt_trans P.hlam2 P.hlam2inf)).le
    have h4 : Real.exp (-(c * lam P τ) * MB ^ s)
        ≤ Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by
      refine le_trans (exp_neg_lam_le_lamInf P hc hMBnn τ) (Real.exp_le_exp.mpr ?_)
      nlinarith [mul_nonneg hβ (sub_nonneg.mpr hlatpow)]
    -- (v) gain conversion (M004.a) with `A := MB2^s ≥ 0`
    have h5 : Real.exp ((lam P t - lam P τ) * MB2 ^ s)
        ≤ Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a) * MB2 ^ s) :=
      nonres_gain_le P ht hτ0 hτ2 hMB2nn
    -- assemble the monotone product (all factors nonnegative)
    have h2nn : 0 ≤ amp k ℓ := by
      unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hτtnn : (0 : ℝ) ≤ t - τ := by linarith
    have c1 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
        ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) := mul_le_mul h1 h2 h2nn hjt0
    have c2 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
        ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * t :=
      mul_le_mul c1 h3 hτtnn (mul_nonneg hjt0 hg2nn)
    have c3 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
        ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * t
            * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) :=
      mul_le_mul c2 h4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg hjt0 hg2nn) ht0)
    exact mul_le_mul c3 h5 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (mul_nonneg hjt0 hg2nn) ht0) (Real.exp_pos _).le)
  -- integrate the `τ`-independent dominator `D` over `[0, t/2]`
  calc ∫⁻ τ in Set.Icc 0 (t / 2), kernelE (Sch P s c) t τ k ℓ
      ≤ ∫⁻ _τ in Set.Icc 0 (t / 2), ENNReal.ofReal D := by
        apply lintegral_mono_ae
        refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun τ hτ => ?_)
        rw [kernelE_Sch]
        exact ENNReal.ofReal_le_ofReal (hpt τ hτ)
    _ = ENNReal.ofReal D * volume (Set.Icc (0 : ℝ) (t / 2)) := by rw [setLIntegral_const]
    _ = ENNReal.ofReal D * ENNReal.ofReal (t / 2) := by rw [Real.volume_Icc, sub_zero]
    _ = ENNReal.ofReal ((t / 2) * D) := by
        rw [← ENNReal.ofReal_mul hDnn]; congr 1; ring

/-- **Step-4 scalar `(t,k)`-taming (M004.c, non-resonant row, `t ≥ 1`).**  The
`τ`-integrated scalar prefactor `(t/2)·⟨t⟩^b·|k|·t·exp(−G_nr·⟨t⟩^{−a}·⟨k,kt⟩ˢ)` is
bounded by an absolute constant `C ≥ 0`, uniformly over `t ≥ 1` and `k`.

Route: set `X := ⟨k, kt⟩ = mixedBracket k.val (modeVel t k)`.  Two lower bounds are
available — the velocity slot `t·|k| ≤ X` (`norm_le_mixedBracket` +
`rmag_modeVel`) and `⟨t⟩ ≤ X` (`X² = 1 + |k|² + t²|k|² ≥ 1 + t² = ⟨t⟩²`).  Split the
decay `exp(−β_t Xˢ) = exp(−β_t Xˢ/2)·exp(−β_t Xˢ/2)` with `β_t = G_nr·⟨t⟩^{−a}`:

* **half one** tames the `|k|` prefactor.  Using `Xˢ ≥ tˢ|k|ˢ` and the uniform
  lower bound `⟨t⟩^{−a}·tˢ ≥ 1/√2^a` (from `⟨t⟩ ≤ √2·t` and `t^{s−a} ≥ 1`, i.e.
  `0 < s − a` = `echo_sub_pos hs1 ha'`), the `|k|`-decay coefficient is bounded below
  by the fixed `μ₀ = G_nr/(2√2^a) > 0`, so `|k|·exp(−β_t Xˢ/2) ≤ C₁` via
  `id_mul_exp_neg_rpow_le`;
* **half two** supplies the `⟨t⟩`-power bookkeeping.  Using `Xˢ ≥ ⟨t⟩ˢ` gives
  `exp(−β_t Xˢ/2) ≤ exp(−(G_nr/2)·⟨t⟩^{s−a})`, and with `t ≤ ⟨t⟩` the polynomial
  `(t/2)·⟨t⟩^b·t ≤ (1/2)·⟨t⟩^{b+2}`, so the residual
  `⟨t⟩^{b+2}·exp(−(G_nr/2)⟨t⟩^{s−a}) ≤ C₂` via `pow_mul_exp_neg_rpow_bounded`
  (`s − a > 0`).

`C := C₁·((1/2)·C₂)`.  `ha'` enters exactly once, through `echo_sub_pos`. -/
theorem nonres_scalarTK_bound (P : LDParameters d) {s : ℝ}
    (hs : 1/3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ k : Lat d,
      (t / 2) * jbr t ^ P.b * rmag (kvec k) * t
        * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
            * mixedBracket k.val (modeVel t k) ^ s) ≤ C := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < s - P.a := echo_sub_pos hs1 ha'
  have ha0 : 0 ≤ P.a := P.ha_lo.le
  have hb0 : 0 ≤ P.b := by linarith [P.hb]
  have hrate : 0 < nonResGainRate P := nonResGainRate_pos P
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2a_pos : (0 : ℝ) < Real.sqrt 2 ^ P.a := Real.rpow_pos_of_pos hsqrt2_pos _
  set μ₀ : ℝ := nonResGainRate P / (2 * Real.sqrt 2 ^ P.a) with hμ₀def
  have hμ₀ : 0 < μ₀ := by
    rw [hμ₀def]; exact div_pos hrate (mul_pos (by norm_num) hsqrt2a_pos)
  obtain ⟨C₁, hC₁, hbd₁⟩ := id_mul_exp_neg_rpow_le (β := μ₀) hμ₀ hs0
  obtain ⟨C₂, hC₂, hbd₂⟩ := pow_mul_exp_neg_rpow_bounded (P := P.b + 2)
    (q := s - P.a) (γ := nonResGainRate P / 2) (by linarith) hq (half_pos hrate)
  refine ⟨C₁ * ((1 / 2) * C₂), mul_nonneg hC₁ (mul_nonneg (by norm_num) hC₂), ?_⟩
  intro t ht k
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hk1 : (1 : ℝ) ≤ rmag (kvec k) := one_le_rmag_kvec k
  have hknn : (0 : ℝ) ≤ rmag (kvec k) := le_trans zero_le_one hk1
  have hks_nn : 0 ≤ rmag (kvec k) ^ s := Real.rpow_nonneg hknn s
  have hjt : 0 < jbr t := jbr_pos t
  have hjta_pos : (0 : ℝ) < jbr t ^ P.a := Real.rpow_pos_of_pos hjt _
  set X := mixedBracket k.val (modeVel t k) with hXdef
  have hXnn : 0 ≤ X := mixedBracket_nonneg _ _
  -- velocity lower bound `t·|k| ≤ X`
  have hXtk : t * rmag (kvec k) ≤ X := by
    -- on-line bracket: `FrequencyLine.mul_latticeNorm_le_mixedBracket_onLine` verbatim
    rw [hXdef, rmag_kvec_eq_latMag]
    exact CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine t k.val
  -- `⟨t⟩ ≤ X`
  have hXjbr : jbr t ≤ X := by
    -- `X² = 1 + |k|² + ‖kt‖²` (`mixedBracket_sq`) and `‖kt‖ = t·|k| ≥ t`, so `X² ≥ 1 + t²`.
    have hk2 : (1 : ℝ) ≤ rmag (kvec k) ^ 2 := by nlinarith [hk1]
    have hrm : rmag (modeVel t k) = t * rmag (kvec k) := by
      rw [rmag_modeVel, abs_of_nonneg ht0]
    have hX2 : X ^ 2 = 1 + latticeNorm k.val ^ 2 + rmag (modeVel t k) ^ 2 :=
      mixedBracket_sq k.val (modeVel t k)
    have hgeq : 1 + t ^ 2 ≤ X ^ 2 := by
      rw [hX2, hrm, mul_pow]
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hk2),
        sq_nonneg (latticeNorm k.val)]
    rw [jbr_real]
    calc Real.sqrt (1 + t ^ 2)
        ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt hgeq
      _ = X := Real.sqrt_sq hXnn
  -- rpow arithmetic pieces
  have hjta_le : jbr t ^ P.a ≤ Real.sqrt 2 ^ P.a * t ^ P.a := by
    have h1 : jbr t ^ P.a ≤ (Real.sqrt 2 * t) ^ P.a :=
      Real.rpow_le_rpow hjt.le (jbr_le_sqrt_two_mul ht) ha0
    rwa [Real.mul_rpow (Real.sqrt_nonneg 2) ht0] at h1
  have hta_le_ts : t ^ P.a ≤ t ^ s := Real.rpow_le_rpow_of_exponent_le ht (by linarith [hq])
  have hXs : t ^ s * rmag (kvec k) ^ s ≤ X ^ s := by
    have h1 : (t * rmag (kvec k)) ^ s ≤ X ^ s :=
      Real.rpow_le_rpow (mul_nonneg ht0 hknn) hXtk hs0.le
    rwa [Real.mul_rpow ht0 hknn] at h1
  have hgoal2 : rmag (kvec k) ^ s * jbr t ^ P.a ≤ Real.sqrt 2 ^ P.a * X ^ s := by
    have hstar : jbr t ^ P.a ≤ Real.sqrt 2 ^ P.a * t ^ s :=
      le_trans hjta_le
        (mul_le_mul_of_nonneg_left hta_le_ts (Real.rpow_nonneg (Real.sqrt_nonneg 2) _))
    calc rmag (kvec k) ^ s * jbr t ^ P.a
        ≤ rmag (kvec k) ^ s * (Real.sqrt 2 ^ P.a * t ^ s) :=
          mul_le_mul_of_nonneg_left hstar hks_nn
      _ = Real.sqrt 2 ^ P.a * (t ^ s * rmag (kvec k) ^ s) := by ring
      _ ≤ Real.sqrt 2 ^ P.a * X ^ s :=
          mul_le_mul_of_nonneg_left hXs (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
  have hprod_ge : (1 / Real.sqrt 2 ^ P.a) * rmag (kvec k) ^ s ≤ jbr t ^ (-P.a) * X ^ s := by
    have lhs_eq : (1 / Real.sqrt 2 ^ P.a) * rmag (kvec k) ^ s
        = rmag (kvec k) ^ s / Real.sqrt 2 ^ P.a := by ring
    have rhs_eq : jbr t ^ (-P.a) * X ^ s = X ^ s / jbr t ^ P.a := by
      rw [Real.rpow_neg hjt.le]; ring
    rw [lhs_eq, rhs_eq, div_le_div_iff₀ hsqrt2a_pos hjta_pos]
    calc rmag (kvec k) ^ s * jbr t ^ P.a
        ≤ Real.sqrt 2 ^ P.a * X ^ s := hgoal2
      _ = X ^ s * Real.sqrt 2 ^ P.a := by ring
  have hXjbrs : jbr t ^ s ≤ X ^ s := Real.rpow_le_rpow hjt.le hXjbr hs0.le
  -- `t ≤ ⟨t⟩`
  have htjt : t ≤ jbr t := by
    rw [jbr_real]
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  set E0 : ℝ := -(nonResGainRate P) * jbr t ^ (-P.a) * X ^ s with hE0
  -- decay split
  have hsplit : Real.exp E0 = Real.exp (E0 / 2) * Real.exp (E0 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  -- half one: tame `|k|`
  have hexp_le1 : Real.exp (E0 / 2) ≤ Real.exp (-μ₀ * rmag (kvec k) ^ s) := by
    apply Real.exp_le_exp.mpr
    rw [hE0]
    have hcoef : (0 : ℝ) ≤ nonResGainRate P / 2 := by linarith
    have hh := mul_le_mul_of_nonneg_left hprod_ge hcoef
    have e_lhs : -(nonResGainRate P) * jbr t ^ (-P.a) * X ^ s / 2
        = -((nonResGainRate P / 2) * (jbr t ^ (-P.a) * X ^ s)) := by ring
    have e_rhs : -μ₀ * rmag (kvec k) ^ s
        = -((nonResGainRate P / 2) * ((1 / Real.sqrt 2 ^ P.a) * rmag (kvec k) ^ s)) := by
      rw [hμ₀def]; ring
    rw [e_lhs, e_rhs]
    exact neg_le_neg hh
  have hb1 : rmag (kvec k) * Real.exp (E0 / 2) ≤ C₁ := by
    calc rmag (kvec k) * Real.exp (E0 / 2)
        ≤ rmag (kvec k) * Real.exp (-μ₀ * rmag (kvec k) ^ s) :=
          mul_le_mul_of_nonneg_left hexp_le1 hknn
      _ ≤ C₁ := hbd₁ (rmag (kvec k)) hknn
  -- half two: `⟨t⟩`-power bookkeeping
  have hexp_le2 : Real.exp (E0 / 2)
      ≤ Real.exp (-(nonResGainRate P / 2) * jbr t ^ (s - P.a)) := by
    apply Real.exp_le_exp.mpr
    rw [hE0]
    have hid : nonResGainRate P * jbr t ^ (-P.a) * jbr t ^ s
        = nonResGainRate P * jbr t ^ (s - P.a) := by
      rw [mul_assoc, ← Real.rpow_add hjt, show -P.a + s = s - P.a from by ring]
    have hstep : nonResGainRate P * jbr t ^ (-P.a) * jbr t ^ s
        ≤ nonResGainRate P * jbr t ^ (-P.a) * X ^ s :=
      mul_le_mul_of_nonneg_left hXjbrs
        (mul_nonneg hrate.le (Real.rpow_nonneg hjt.le _))
    nlinarith [hstep, hid]
  have hpoly : (t / 2) * jbr t ^ P.b * t ≤ (1 / 2) * jbr t ^ (P.b + 2) := by
    have hjbrb_nn : 0 ≤ jbr t ^ P.b := (Real.rpow_pos_of_pos hjt _).le
    have ht2r : t ^ 2 ≤ jbr t ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [htjt, ht0]
    have hrw2 : jbr t ^ (P.b + 2) = jbr t ^ P.b * jbr t ^ (2 : ℝ) := Real.rpow_add hjt _ _
    calc (t / 2) * jbr t ^ P.b * t
        = (1 / 2) * jbr t ^ P.b * t ^ 2 := by ring
      _ ≤ (1 / 2) * jbr t ^ P.b * jbr t ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left ht2r (mul_nonneg (by norm_num) hjbrb_nn)
      _ = (1 / 2) * jbr t ^ (P.b + 2) := by rw [hrw2]; ring
  have hb2 : (t / 2) * jbr t ^ P.b * t * Real.exp (E0 / 2) ≤ (1 / 2) * C₂ := by
    have hexpnn : 0 ≤ Real.exp (E0 / 2) := (Real.exp_pos _).le
    calc (t / 2) * jbr t ^ P.b * t * Real.exp (E0 / 2)
        ≤ (1 / 2) * jbr t ^ (P.b + 2) * Real.exp (E0 / 2) :=
          mul_le_mul_of_nonneg_right hpoly hexpnn
      _ ≤ (1 / 2) * jbr t ^ (P.b + 2)
            * Real.exp (-(nonResGainRate P / 2) * jbr t ^ (s - P.a)) :=
          mul_le_mul_of_nonneg_left hexp_le2
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hjt.le _))
      _ = (1 / 2) * (jbr t ^ (P.b + 2)
            * Real.exp (-(nonResGainRate P / 2) * jbr t ^ (s - P.a))) := by ring
      _ ≤ (1 / 2) * C₂ :=
          mul_le_mul_of_nonneg_left (hbd₂ (jbr t) (one_le_jbr t)) (by norm_num)
  have hb2nn : 0 ≤ (t / 2) * jbr t ^ P.b * t * Real.exp (E0 / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hjt.le _)) ht0)
      (Real.exp_pos _).le
  -- assemble
  rw [hsplit]
  have hfactor : (t / 2) * jbr t ^ P.b * rmag (kvec k) * t
        * (Real.exp (E0 / 2) * Real.exp (E0 / 2))
      = (rmag (kvec k) * Real.exp (E0 / 2))
          * ((t / 2) * jbr t ^ P.b * t * Real.exp (E0 / 2)) := by ring
  rw [hfactor]
  exact mul_le_mul hb1 hb2 hb2nn hC₁

/-- **`k`-shifted unweighted lattice tail (M004.d helper).**  For each fixed
`k : Lat d`, the shifted Gevrey lattice tail `∑'_{ℓ:Lat d} e^{−β|k−ℓ|ˢ}` is bounded
(uniformly in `k`) by the full Euclidean lattice constant `echoLatConstD β s`.
The reindex `ℓ ↦ k.val − ℓ.val` is injective into `ℤ^d`; enlarging the range to all
of `ℤ^d` gives the `k`-independent bound (mirrors `summable_weighted_latMag_shift`
+ `echo_regionO_tsum`, but without the `|k|` weight — that prefactor is tamed
separately by the scalar `nonres_scalarTK_bound`). -/
theorem exp_neg_latMag_shift_tsum_le {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1)
    (k : Lat d) :
    (∑' ℓ : Lat d, Real.exp (-β * latMag (k.val - ℓ.val) ^ s))
      ≤ echoLatConstD (d := d) β s := by
  have hinj : Function.Injective (fun ℓ : Lat d => k.val - ℓ.val) := by
    intro ℓ ℓ' h
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply] at hi
    omega
  have hg : Summable (fun m : LatticeVec d => Real.exp (-β * latMag m ^ s)) :=
    summable_exp_neg_latMag_rpow hβ hs hs1
  have hcomp_eq : (fun ℓ : Lat d => Real.exp (-β * latMag (k.val - ℓ.val) ^ s))
      = (fun m : LatticeVec d => Real.exp (-β * latMag m ^ s)) ∘ (fun ℓ : Lat d => k.val - ℓ.val) := by
    funext ℓ; simp only [Function.comp_apply]
  have hf : Summable (fun ℓ : Lat d => Real.exp (-β * latMag (k.val - ℓ.val) ^ s)) := by
    rw [hcomp_eq]; exact hg.comp_injective hinj
  have hcmp : (∑' ℓ : Lat d, Real.exp (-β * latMag (k.val - ℓ.val) ^ s))
      ≤ ∑' m : LatticeVec d, Real.exp (-β * latMag m ^ s) :=
    Summable.tsum_le_tsum_of_inj (fun ℓ : Lat d => k.val - ℓ.val) hinj
      (fun m _ => (Real.exp_pos _).le)
      (fun ℓ => le_of_eq rfl) hf hg
  rw [show echoLatConstD (d := d) β s = ∑' m : LatticeVec d, Real.exp (-β * latMag m ^ s) from rfl]
  exact hcmp

/-- **Non-resonant row bound, large-time branch `t ≥ 1` (M004.d, `lemma_001` half).**
For `t ≥ 1` the non-resonant row mass `nonResRowSum P s c t k` is bounded by an
absolute constant `C`, uniformly in `t` and `k`.  Route (Steps 1–4 assembled):
bound each `ℓ`-fiber by `nonResRow_integrand_le` (M004.b); the real dominator
factors as `scalarTK · (1/|ℓ|) · e^{−(c·λ_∞)|k−ℓ|ˢ}` with
`scalarTK = (t/2)·⟨t⟩^b·|k|·t·e^{−G_nr·⟨t⟩^{−a}·⟨k,kt⟩ˢ}`; drop `1/|ℓ| ≤ 1`
(`one_le_rmag_kvec`) — actually `|k|/|ℓ| ≤ |k|` (`div_le_self`) — pull the `(t,k)`
scalar out of the `ℓ`-sum and bound it by `nonres_scalarTK_bound` (M004.c, needs
`1/3 < s`, `s ≤ 1`, `P.a < (3s−1)/2`), and sum the residual `k`-shifted lattice
tail via `exp_neg_latMag_shift_tsum_le`.  `C := C₄ · echoLatConstD (c·λ_∞) s ≥ 0`. -/
theorem nonres_row_bound_large (P : LDParameters d) {s c : ℝ}
    (hc : 0 < c) (hs : 1/3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ k : Lat d,
      nonResRowSum P s c t k ≤ ENNReal.ofReal C := by
  have hs0 : 0 < s := by linarith
  have hβ : 0 < c * P.lamInf := mul_pos hc (lt_trans P.hlam2 P.hlam2inf)
  obtain ⟨C₄, hC₄nn, hC₄⟩ := nonres_scalarTK_bound P hs hs1 ha'
  refine ⟨C₄ * echoLatConstD (d := d) (c * P.lamInf) s,
    mul_nonneg hC₄nn (echoLatConstD_nonneg _ _), ?_⟩
  intro t ht k
  have ht0 : (0 : ℝ) ≤ t := by linarith
  -- per-`ℓ` fiber bound: enlarge the M004.b dominator to `C₄ · e^{−(c·λ_∞)|k−ℓ|ˢ}`
  have hfiber : ∀ ℓ : Lat d,
      (∫⁻ τ in Set.Icc 0 (t / 2), kernelE (Sch P s c) t τ k ℓ)
        ≤ ENNReal.ofReal (C₄ * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) := by
    intro ℓ
    refine le_trans (nonResRow_integrand_le P hc hs0 ht k ℓ) (ENNReal.ofReal_le_ofReal ?_)
    have hℓ1 : (1 : ℝ) ≤ rmag (kvec ℓ) := one_le_rmag_kvec ℓ
    have hdiv : rmag (kvec k) / rmag (kvec ℓ) ≤ rmag (kvec k) :=
      div_le_self (rmag_nonneg _) hℓ1
    have hE1nn : (0 : ℝ) ≤ Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) :=
      (Real.exp_pos _).le
    have hpre_nn : (0 : ℝ) ≤ (t / 2) * jbr t ^ P.b * t
        * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
        * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
            * mixedBracket k.val (modeVel t k) ^ s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (Real.rpow_nonneg (jbr_pos t).le _)) ht0) hE1nn) (Real.exp_pos _).le
    calc (t / 2) * (jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * t
            * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
            * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
                * mixedBracket k.val (modeVel t k) ^ s))
          = ((t / 2) * jbr t ^ P.b * t
              * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
              * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
                  * mixedBracket k.val (modeVel t k) ^ s))
            * (rmag (kvec k) / rmag (kvec ℓ)) := by ring
      _ ≤ ((t / 2) * jbr t ^ P.b * t
              * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
              * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
                  * mixedBracket k.val (modeVel t k) ^ s))
            * rmag (kvec k) := mul_le_mul_of_nonneg_left hdiv hpre_nn
      _ = ((t / 2) * jbr t ^ P.b * rmag (kvec k) * t
              * Real.exp (-(nonResGainRate P) * jbr t ^ (-P.a)
                  * mixedBracket k.val (modeVel t k) ^ s))
            * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by ring
      _ ≤ C₄ * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) :=
          mul_le_mul_of_nonneg_right (hC₄ t ht k) hE1nn
  -- summability of the enlarged fiber majorant (`k`-shifted lattice tail, scaled)
  have hinj : Function.Injective (fun ℓ : Lat d => k.val - ℓ.val) := by
    intro ℓ ℓ' h
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply] at hi
    omega
  have hshift_sum : Summable (fun ℓ : Lat d =>
      Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
    (summable_exp_neg_latMag_rpow (d := d) hβ hs0 hs1).comp_injective hinj
  -- assemble the `ℓ`-sum
  calc nonResRowSum P s c t k
      = ∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2), kernelE (Sch P s c) t τ k ℓ := rfl
    _ ≤ ∑' ℓ : Lat d,
          ENNReal.ofReal (C₄ * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
        ENNReal.tsum_le_tsum hfiber
    _ = ENNReal.ofReal
          (∑' ℓ : Lat d, C₄ * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun ℓ => mul_nonneg hC₄nn (Real.exp_pos _).le) (hshift_sum.mul_left C₄)).symm
    _ = ENNReal.ofReal
          (C₄ * ∑' ℓ : Lat d, Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) := by
        rw [tsum_mul_left]
    _ ≤ ENNReal.ofReal (C₄ * echoLatConstD (d := d) (c * P.lamInf) s) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left
          (exp_neg_latMag_shift_tsum_le hβ hs0 hs1 k) hC₄nn

/-! ### Non-resonant small-time row bound `0 ≤ t ≤ 1` (M004.e, `lemma_001` half)

The `t ≥ 1` non-resonant row bound (`nonres_row_bound_large`) dropped the velocity slot and
converted the gain to a `⟨t⟩`-power; that route DIVERGES as `t → 0`.  The small-time branch
instead mirrors the *resonant* small-time bound `echo_row_smalltime_le`: the `[0,t/2]` window is
split at the resonance threshold into `Res` (amplitude comparability `|k| ≤ (100/99)|ℓ|`, in fact
`|ℓ| > (99/50)|k|` here) and `RegionO` (velocity slot `(1/100)|k|t ≤ |kt−ℓτ|`, `|k|·t` tamed by the
Gevrey sup bound `exists_regionO_sup_bound_pow1`), with the `∫_{[0,t/2]}(t−τ) = 3t²/8 ≤ 3/8` time
factor (`t ≤ 1`) supplying the extra `t²` that kills the `|k|` prefactor.  The gain is dropped by
the always-valid `gain_le_one_fallback`.

Because `[0,t/2]` forbids the `⟨t⟩^b/⟨τ⟩^b ≤ 2^b` bound (`jbr_ratio_le_two_pow` needs `τ ≥ t/2`), a
dedicated non-resonant majorant `rowMajorantNR` (using `⟨t⟩^b` via `one_le_jbr`, gain dropped) and
its `∫⁻`-bridge replace `rowMajorant`/`kernelE_setLIntegral_le_ofReal_of_subset`.  On `t ≤ 1`,
`⟨t⟩ ≤ 2`, so `⟨t⟩^b ≤ 2^b` recovers the resonant constants. -/

/-- **`lemma_007` analogue on the non-resonant window `[0,t/2]`.**  If the resonant set meets
`[0,t/2]` (some `τ ∈ [0,t/2]` with `|kt − ℓτ| < (1/100)|k|t`), then `|k| ≤ (100/99)|ℓ|`.  Reverse
triangle at the witness gives `(99/100)|k|t < τ|ℓ| ≤ (t/2)|ℓ|`, hence `|ℓ| > (99/50)|k|` (a strictly
better ratio than the resonant `[t/2,t]` window; the weaker `(100/99)` bound suffices downstream). -/
theorem k_le_of_resonant_nonres (t : ℝ) (ht : 0 < t) (k ℓ : Lat d)
    (hres : ∃ τ ∈ Set.Icc (0 : ℝ) (t / 2),
      rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t) :
    rmag (kvec k) ≤ (100 / 99) * rmag (kvec ℓ) := by
  obtain ⟨τ, ⟨hτ0, hτhi⟩, hlt⟩ := hres
  have hK0 : 0 ≤ rmag (kvec k) := rmag_nonneg _
  have hL0 : 0 ≤ rmag (kvec ℓ) := rmag_nonneg _
  have hrev : |t * rmag (kvec k) - τ * rmag (kvec ℓ)| ≤ rmag (modeVel t k - modeVel τ ℓ) :=
    rmag_modeVel_sub_ge t τ ht.le hτ0 k ℓ
  have hb : |t * rmag (kvec k) - τ * rmag (kvec ℓ)| < (1 / 100) * rmag (kvec k) * t :=
    lt_of_le_of_lt hrev hlt
  rw [abs_lt] at hb
  obtain ⟨_, hhi⟩ := hb
  have hτL : τ * rmag (kvec ℓ) ≤ (t / 2) * rmag (kvec ℓ) :=
    mul_le_mul_of_nonneg_right hτhi hL0
  have hstep : (99 / 100) * rmag (kvec k) * t < (t / 2) * rmag (kvec ℓ) := by
    nlinarith [hhi, hτL]
  nlinarith [hstep, ht, hL0, mul_nonneg (show (0 : ℝ) ≤ t / 2 by linarith) hL0]

/-- The per-`ℓ` **non-resonant row majorant**: `⟨t⟩^b · (‖k‖/‖ℓ‖) · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ,
kt−ℓτ⟩ˢ)`, with the gain **dropped** (bounded by `1` via `gain_le_one_fallback`).  Unlike
`rowMajorant` it uses `⟨t⟩^b` (valid on `[0,t/2]` via `one_le_jbr`, where the `2^b` ratio fails). -/
noncomputable def rowMajorantNR (P : LDParameters d) (s c t : ℝ) (k ℓ : Lat d) (τ : ℝ) : ℝ :=
  jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
    * Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)

/-- The non-resonant row majorant is nonnegative where `τ ≤ t` (there `t − τ ≥ 0`). -/
theorem rowMajorantNR_nonneg (P : LDParameters d) {s c t τ : ℝ} (hτt : τ ≤ t) (k ℓ : Lat d) :
    0 ≤ rowMajorantNR P s c t k ℓ τ := by
  unfold rowMajorantNR
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (Real.exp_pos _).le
  · exact Real.rpow_nonneg (jbr_pos t).le _
  · exact div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  · linarith

/-- The non-resonant row majorant is continuous in `τ` (input to `IntegrableOn`). -/
theorem continuous_rowMajorantNR (P : LDParameters d) (s c t : ℝ) (k ℓ : Lat d) :
    Continuous (fun τ : ℝ => rowMajorantNR P s c t k ℓ τ) := by
  unfold rowMajorantNR
  have hvel : Continuous (fun τ : ℝ => (modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))) :=
    continuous_const.sub (continuous_modeVel ℓ)
  have hmb1 : Continuous (fun τ : ℝ =>
      mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
    ((continuous_mixedBracket_snd (k.val - ℓ.val)).comp hvel).rpow_const
      (fun τ => Or.inl (mixedBracket_pos _ _).ne')
  have hexp1 : Continuous (fun τ : ℝ =>
      Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
    (continuous_const.mul hmb1).rexp
  exact (continuous_const.mul (continuous_const.sub continuous_id)).mul hexp1

/-- **(Non-resonant pointwise domination.)**  For `0 ≤ τ ≤ t`, `Sch ≤ rowMajorantNR`.  Route:
(i) `⟨t⟩^b/⟨τ⟩^b ≤ ⟨t⟩^b` (`one_le_jbr` + `div_le_self`), (ii) `amp ≤ |k|/|ℓ|` (`amp_le_ratio`),
(iii) `t − τ ≥ 0`, (iv) `λ`-floor reduction (`exp_neg_lam_le_lamInf`), (v) gain `≤ 1`
(`gain_le_one_fallback`, valid for all `0 ≤ t`).  The velocity slot is *kept* (unlike M004.b). -/
theorem Sch_le_rowMajorantNR (P : LDParameters d) {s c t τ : ℝ} (hc : 0 < c)
    (ht0 : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (k ℓ : Lat d) :
    Sch P s c t τ k ℓ ≤ rowMajorantNR P s c t k ℓ τ := by
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have htau : (0 : ℝ) ≤ t - τ := by linarith
  unfold Sch rowMajorantNR
  rw [if_pos hτt]
  set MB := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  set MB2 := mixedBracket k.val (modeVel t k) with hMB2
  have hMBnn : 0 ≤ MB ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
  have hjt0 : (0 : ℝ) ≤ jbr t ^ P.b := Real.rpow_nonneg (jbr_pos t).le _
  have hjτ1 : (1 : ℝ) ≤ jbr τ ^ P.b := by
    calc (1 : ℝ) = 1 ^ P.b := (Real.one_rpow _).symm
      _ ≤ jbr τ ^ P.b := Real.rpow_le_rpow (by norm_num) (one_le_jbr τ) hb0
  have h1 : jbr t ^ P.b / jbr τ ^ P.b ≤ jbr t ^ P.b := div_le_self hjt0 hjτ1
  have h2 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
  have h4 : Real.exp (-(c * lam P τ) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    exp_neg_lam_le_lamInf P hc hMBnn τ
  have hgain : Real.exp ((lam P t - lam P τ) * MB2 ^ s) ≤ 1 :=
    gain_le_one_fallback P s t τ MB2 ht0 hτ0 hτt (mixedBracket_nonneg _ _)
  have h2nn : 0 ≤ amp k ℓ := by
    unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hg2nn : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  have c1 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
      ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) := mul_le_mul h1 h2 h2nn hjt0
  have c2 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ) :=
    mul_le_mul_of_nonneg_right c1 htau
  have c3 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
      ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ) * Real.exp (-(c * P.lamInf) * MB ^ s) :=
    mul_le_mul c2 h4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg hjt0 hg2nn) htau)
  have hbasenn : 0 ≤ jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      * Real.exp (-(c * lam P τ) * MB ^ s) :=
    mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg hjt0 (Real.rpow_nonneg (jbr_pos τ).le _)) h2nn) htau) (Real.exp_pos _).le
  calc jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
        * Real.exp ((lam P t - lam P τ) * MB2 ^ s)
      ≤ jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s) :=
        mul_le_of_le_one_right hbasenn hgain
    _ ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-(c * P.lamInf) * MB ^ s) := c3

/-- **(∫⁻ bridge, non-resonant.)**  The `ℝ≥0∞ ↔ ℝ` seam on a measurable `S ⊆ [0,t/2]`:
`∫⁻ ofReal(Sch) ≤ ofReal(∫ rowMajorantNR)`, via pointwise `Sch_le_rowMajorantNR` and
`ofReal_integral_eq_lintegral_ofReal` on the continuous nonnegative majorant. -/
theorem kernelE_setLIntegral_le_ofReal_NR (P : LDParameters d) {s c t : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) (k ℓ : Lat d) {S : Set ℝ} (hSmeas : MeasurableSet S)
    (hSsub : S ⊆ Set.Icc 0 (t / 2)) :
    ∫⁻ τ in S, kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal (∫ τ in S, rowMajorantNR P s c t k ℓ τ) := by
  have htt : t / 2 ≤ t := by linarith
  have hnn : 0 ≤ᵐ[volume.restrict S] (fun τ => rowMajorantNR P s c t k ℓ τ) :=
    (ae_restrict_iff' hSmeas).mpr
      (ae_of_all _ fun τ hτ => rowMajorantNR_nonneg P (le_trans (hSsub hτ).2 htt) k ℓ)
  have hint : IntegrableOn (fun τ => rowMajorantNR P s c t k ℓ τ) S :=
    ((continuous_rowMajorantNR P s c t k ℓ).integrableOn_Icc).mono_set hSsub
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun τ hτ => ?_)
  rw [kernelE_Sch]
  exact ENNReal.ofReal_le_ofReal
    (Sch_le_rowMajorantNR P hc ht (hSsub hτ).1 (le_trans (hSsub hτ).2 htt) k ℓ)

/-! ### Resonant **column** majorant on the t-window `[τ,2τ]` (M005.b)

The column half of the resonant kernel integrates the kernel over the **time slot** `t`
(with `τ` fixed) on the window `[τ,2τ]`.  This window is `τ ≤ t ≤ 2τ ⟺ t/2 ≤ τ ≤ t` — the *same*
relation as the resonant **row** window — so the `⟨t⟩^b/⟨τ⟩^b ≤ 2^b` bound (`jbr_ratio_le_two_pow`)
applies here (unlike the row-nonres window `[0,t/2]` of M004.b, which forbade `2^b` and needed
`⟨t⟩^b`).  We build the transpose of `rowMajorantNR`/`Sch_le_rowMajorantNR`/`kernelE_setLIntegral_le_ofReal_NR`:
the mixed-bracket velocity-slot decay factor is **kept unsplit** (the small-τ and large-τ branches
downstream split it differently), and the gain is dropped by the always-valid `gain_le_one_fallback`. -/

/-- The per-`ℓ` **resonant column majorant** (transpose of `rowMajorantNR`; integration
variable `t`): `2^b · (‖k‖/‖ℓ‖) · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ)`, gain **dropped**.
Unlike the row-nonres majorant it uses `2^b`, valid on `[τ,2τ]` via `jbr_ratio_le_two_pow`. -/
noncomputable def colMajorantRes (P : LDParameters d) (s c τ : ℝ) (ℓ k : Lat d) (t : ℝ) : ℝ :=
  2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
    * Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)

/-- The resonant column majorant is nonnegative where `τ ≤ t` (there `t − τ ≥ 0`). -/
theorem colMajorantRes_nonneg (P : LDParameters d) {s c τ t : ℝ} (hτt : τ ≤ t) (ℓ k : Lat d) :
    0 ≤ colMajorantRes P s c τ ℓ k t := by
  unfold colMajorantRes
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) (Real.exp_pos _).le
  · exact Real.rpow_nonneg (by norm_num) _
  · exact div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  · linarith

/-- The resonant column majorant is continuous in `t` (input to `IntegrableOn`).  The only
`t`-dependent slot is `modeVel t k` inside the mixed bracket. -/
theorem continuous_colMajorantRes (P : LDParameters d) (s c τ : ℝ) (ℓ k : Lat d) :
    Continuous (fun t : ℝ => colMajorantRes P s c τ ℓ k t) := by
  unfold colMajorantRes
  have hvel : Continuous (fun t : ℝ => (modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))) :=
    (continuous_modeVel k).sub continuous_const
  have hmb1 : Continuous (fun t : ℝ =>
      mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
    ((continuous_mixedBracket_snd (k.val - ℓ.val)).comp hvel).rpow_const
      (fun t => Or.inl (mixedBracket_pos _ _).ne')
  have hexp1 : Continuous (fun t : ℝ =>
      Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
    (continuous_const.mul hmb1).rexp
  exact (continuous_const.mul (continuous_id.sub continuous_const)).mul hexp1

/-- **(Resonant pointwise domination, column.)**  For `0 ≤ τ ≤ t ≤ 2τ`,
`Sch ≤ colMajorantRes`.  Route: (i) `⟨t⟩^b/⟨τ⟩^b ≤ 2^b` (`jbr_ratio_le_two_pow`, since
`τ ∈ [t/2,t]`), (ii) `amp ≤ |k|/|ℓ|` (`amp_le_ratio`), (iii) `t − τ ≥ 0`, (iv) `λ`-floor
reduction (`exp_neg_lam_le_lamInf`), (v) gain `≤ 1` (`gain_le_one_fallback`).  Velocity slot kept. -/
theorem Sch_le_colMajorantRes (P : LDParameters d) {s c t τ : ℝ} (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (ht2 : t ≤ 2 * τ) (k ℓ : Lat d) :
    Sch P s c t τ k ℓ ≤ colMajorantRes P s c τ ℓ k t := by
  have ht0 : (0 : ℝ) ≤ t := le_trans hτ0 hτt
  have htau : (0 : ℝ) ≤ t - τ := by linarith
  unfold Sch colMajorantRes
  rw [if_pos hτt]
  set MB := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  set MB2 := mixedBracket k.val (modeVel t k) with hMB2
  have hMBnn : 0 ≤ MB ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
  have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
  have hτmem : τ ∈ Set.Icc (t / 2) t := ⟨by linarith, hτt⟩
  have h1 : jbr t ^ P.b / jbr τ ^ P.b ≤ 2 ^ P.b := jbr_ratio_le_two_pow P ht0 hτmem
  have h2 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
  have h4 : Real.exp (-(c * lam P τ) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    exp_neg_lam_le_lamInf P hc hMBnn τ
  have hgain : Real.exp ((lam P t - lam P τ) * MB2 ^ s) ≤ 1 :=
    gain_le_one_fallback P s t τ MB2 ht0 hτ0 hτt (mixedBracket_nonneg _ _)
  have h2nn : 0 ≤ amp k ℓ := by
    unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hg2nn : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  have c1 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) := mul_le_mul h1 h2 h2nn h2b0
  have c2 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ) :=
    mul_le_mul_of_nonneg_right c1 htau
  have c3 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
          * Real.exp (-(c * P.lamInf) * MB ^ s) :=
    mul_le_mul c2 h4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2b0 hg2nn) htau)
  have hbasenn : 0 ≤ jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      * Real.exp (-(c * lam P τ) * MB ^ s) :=
    mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos τ).le _)) h2nn)
        htau) (Real.exp_pos _).le
  calc jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
        * Real.exp ((lam P t - lam P τ) * MB2 ^ s)
      ≤ jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s) :=
        mul_le_of_le_one_right hbasenn hgain
    _ ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-(c * P.lamInf) * MB ^ s) := c3

/-- **(∫⁻ bridge, resonant column.)**  The `ℝ≥0∞ ↔ ℝ` seam on a measurable `S ⊆ [τ,2τ]`
(integration variable `t`): `∫⁻ ofReal(Sch) ≤ ofReal(∫ colMajorantRes)`, via pointwise
`Sch_le_colMajorantRes` and `ofReal_integral_eq_lintegral_ofReal` on the continuous nonnegative
majorant.  Mirror of `kernelE_setLIntegral_le_ofReal_NR` with the roles of `t` and `τ` swapped. -/
theorem kernelE_setLIntegral_le_ofReal_col (P : LDParameters d) {s c τ : ℝ} (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (k ℓ : Lat d) {S : Set ℝ} (hSmeas : MeasurableSet S)
    (hSsub : S ⊆ Set.Icc τ (2 * τ)) :
    ∫⁻ t in S, kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal (∫ t in S, colMajorantRes P s c τ ℓ k t) := by
  have hnn : 0 ≤ᵐ[volume.restrict S] (fun t => colMajorantRes P s c τ ℓ k t) :=
    (ae_restrict_iff' hSmeas).mpr
      (ae_of_all _ fun t ht => colMajorantRes_nonneg P (hSsub ht).1 ℓ k)
  have hint : IntegrableOn (fun t => colMajorantRes P s c τ ℓ k t) S :=
    ((continuous_colMajorantRes P s c τ ℓ k).integrableOn_Icc).mono_set hSsub
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun t ht => ?_)
  rw [kernelE_Sch]
  exact ENNReal.ofReal_le_ofReal
    (Sch_le_colMajorantRes P hc hτ0 (hSsub ht).1 (hSsub ht).2 k ℓ)

/-! ### Gain-RETAINING resonant column majorant on `[τ,2τ]` (M005.f, large-`τ` branch)

The gain-dropped `colMajorantRes` above suffices for the small-`τ` branch (window
`[τ,2τ] ⊆ [0,2]`, no `τ`-growth), but its `∫_{[τ,2τ]}` is **`τ`-unbounded** for large `τ`
(counterexample `ℓ=2e₀, k=e₀`: the drift `kt−ℓτ` vanishes at the window edge `t=2τ`).
For the large-`τ` branch we therefore build a **gain-retaining** transpose that KEEPS the
antitone-`λ` gain `exp((λ(t)−λ(τ))·⟨k,kt⟩ˢ)` verbatim (no `gain_le_one_fallback`, rate NOT
lowered to `λ∞`), while still using the window bound `⟨t⟩^b/⟨τ⟩^b ≤ 2^b` (valid because
`τ ≤ t ≤ 2τ ⟺ t/2 ≤ τ ≤ t`).  This is the `[τ,2τ]` transpose of the far-tail (`t ≥ 2τ`)
`echoColMajorantG` (only the window differs).  It is placed ALONGSIDE the landed
`colMajorantRes`; the small-`τ` branch `res_col_bound_small` still consumes the latter. -/

/-- The per-`(τ,ℓ,k)` **gain-retaining resonant column majorant** on the window `[τ,2τ]`,
as a function of the output time `t`:
`2^b · (‖k‖/‖ℓ‖) · (t−τ) · exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ)`.
Amplitude reduced to the length ratio, weight ratio bounded by `2^b` (window `[τ,2τ]`), drift
rate lowered to the `τ`-independent floor `λ_∞`, and — crucially — the **gain factor kept
verbatim**.  It dominates `Sch` on `0 ≤ τ ≤ t ≤ 2τ` (`Sch_le_resColMajorantG`). -/
noncomputable def resColMajorantG (P : LDParameters d) (s c τ : ℝ) (ℓ k : Lat d) (t : ℝ) : ℝ :=
  2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
    * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
    * Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)

/-- The gain-retaining resonant column majorant is nonnegative where `τ ≤ t` (there
`t − τ ≥ 0`; every other factor is nonnegative unconditionally). -/
theorem resColMajorantG_nonneg (P : LDParameters d) {s c τ t : ℝ} (hτt : τ ≤ t) (ℓ k : Lat d) :
    0 ≤ resColMajorantG P s c τ ℓ k t := by
  unfold resColMajorantG
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · exact Real.rpow_nonneg (by norm_num) _
  · exact div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  · linarith
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

/-- The gain-retaining resonant column majorant is continuous in the output time `t`
(input to `IntegrableOn`).  Every factor is a continuous function of `t`; mirror of
`continuous_echoColMajorantG` with `jbr t ^ b` replaced by the constant `2^b`. -/
theorem continuous_resColMajorantG (P : LDParameters d) (s c τ : ℝ) (ℓ k : Lat d) :
    Continuous (fun t => resColMajorantG P s c τ ℓ k t) := by
  unfold resColMajorantG
  have hsub : Continuous (fun t : ℝ => t - τ) := continuous_id.sub continuous_const
  have hmb2 : Continuous (fun t : ℝ => mixedBracket k.val (modeVel t k) ^ s) :=
    ((continuous_mixedBracket_snd k.val).comp (continuous_modeVel k)).rpow_const
      (fun t => Or.inl (mixedBracket_pos _ _).ne')
  have hexp2 : Continuous (fun t : ℝ =>
      Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)) :=
    (((continuous_lam P).sub continuous_const).mul hmb2).rexp
  have hvel1 : Continuous (fun t : ℝ => (modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))) :=
    (continuous_modeVel k).sub continuous_const
  have hmb1 : Continuous (fun t : ℝ =>
      mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
    ((continuous_mixedBracket_snd (k.val - ℓ.val)).comp hvel1).rpow_const
      (fun t => Or.inl (mixedBracket_pos _ _).ne')
  have hexp1 : Continuous (fun t : ℝ =>
      Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
    (continuous_const.mul hmb1).rexp
  exact (((continuous_const.mul hsub).mul hexp2).mul hexp1)

/-- **(Gain-retaining resonant pointwise domination, column.)**  For `0 ≤ τ ≤ t ≤ 2τ`,
`Sch ≤ resColMajorantG`.  Route: (i) `⟨t⟩^b/⟨τ⟩^b ≤ 2^b` (`jbr_ratio_le_two_pow`, since
`τ ∈ [t/2,t]`), (ii) `amp ≤ |k|/|ℓ|` (`amp_le_ratio`), (iii) `t − τ ≥ 0`, (iv) `λ`-floor
reduction of the drift (`exp_neg_lam_le_lamInf`), and — unlike `Sch_le_colMajorantRes` — the
gain factor is KEPT: it is common to both sides, so it survives a `mul_le_mul_of_nonneg_right`
by the (nonnegative) gain, with the `t`-independent and reordered factors settled by `ring`. -/
theorem Sch_le_resColMajorantG (P : LDParameters d) {s c t τ : ℝ} (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (ht2 : t ≤ 2 * τ) (k ℓ : Lat d) :
    Sch P s c t τ k ℓ ≤ resColMajorantG P s c τ ℓ k t := by
  have ht0 : (0 : ℝ) ≤ t := le_trans hτ0 hτt
  have htau : (0 : ℝ) ≤ t - τ := by linarith
  unfold Sch resColMajorantG
  rw [if_pos hτt]
  set MB := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  set MB2 := mixedBracket k.val (modeVel t k) with hMB2
  have hMBnn : 0 ≤ MB ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
  have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
  have hτmem : τ ∈ Set.Icc (t / 2) t := ⟨by linarith, hτt⟩
  have h1 : jbr t ^ P.b / jbr τ ^ P.b ≤ 2 ^ P.b := jbr_ratio_le_two_pow P ht0 hτmem
  have h2 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
  have h4 : Real.exp (-(c * lam P τ) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    exp_neg_lam_le_lamInf P hc hMBnn τ
  have h2nn : 0 ≤ amp k ℓ := by
    unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hg2nn : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  have c1 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) := mul_le_mul h1 h2 h2nn h2b0
  have c2 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ) :=
    mul_le_mul_of_nonneg_right c1 htau
  have c3 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
          * Real.exp (-(c * P.lamInf) * MB ^ s) :=
    mul_le_mul c2 h4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg h2b0 hg2nn) htau)
  -- keep the common gain factor `exp((λ t − λ τ)·MB2ˢ)` and reorder the target by `ring`
  calc jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
        * Real.exp ((lam P t - lam P τ) * MB2 ^ s)
      ≤ (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
          * Real.exp (-(c * P.lamInf) * MB ^ s)) * Real.exp ((lam P t - lam P τ) * MB2 ^ s) :=
        mul_le_mul_of_nonneg_right c3 (Real.exp_pos _).le
    _ = 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
          * Real.exp ((lam P t - lam P τ) * MB2 ^ s)
          * Real.exp (-(c * P.lamInf) * MB ^ s) := by ring

/-- **(∫⁻ bridge, resonant column, gain-retaining.)**  The `ℝ≥0∞ ↔ ℝ` seam on a measurable
`S ⊆ [τ,2τ]` (integration variable `t`): `∫⁻ ofReal(Sch) ≤ ofReal(∫ resColMajorantG)`, via
pointwise `Sch_le_resColMajorantG` and `ofReal_integral_eq_lintegral_ofReal` on the continuous
nonnegative majorant.  Mirror of `kernelE_setLIntegral_le_ofReal_col` with the gain-retaining
majorant. -/
theorem kernelE_setLIntegral_le_ofReal_colG (P : LDParameters d) {s c τ : ℝ} (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (k ℓ : Lat d) {S : Set ℝ} (hSmeas : MeasurableSet S)
    (hSsub : S ⊆ Set.Icc τ (2 * τ)) :
    ∫⁻ t in S, kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal (∫ t in S, resColMajorantG P s c τ ℓ k t) := by
  have hnn : 0 ≤ᵐ[volume.restrict S] (fun t => resColMajorantG P s c τ ℓ k t) :=
    (ae_restrict_iff' hSmeas).mpr
      (ae_of_all _ fun t ht => resColMajorantG_nonneg P (hSsub ht).1 ℓ k)
  have hint : IntegrableOn (fun t => resColMajorantG P s c τ ℓ k t) S :=
    ((continuous_resColMajorantG P s c τ ℓ k).integrableOn_Icc).mono_set hSsub
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun t ht => ?_)
  rw [kernelE_Sch]
  exact ENNReal.ofReal_le_ofReal
    (Sch_le_resColMajorantG P hc hτ0 (hSsub ht).1 (hSsub ht).2 k ℓ)

/-- **Resonant column bound, small-`τ` branch `0 ≤ τ ≤ 1` (M005.c, `lemma_003` half).**
For `0 ≤ τ ≤ 1` the resonant column mass `resColSum P s c τ ℓ` is bounded by the
absolute constant `2^b · colWeightedTailConst (c·λ_∞) s`, uniformly in `τ ∈ [0,1]` and `ℓ`.
This is the EASY column branch (the risk role inverts vs the row): the `t`-window `[τ,2τ]`
has length `2τ − τ = τ ≤ 1` and drift `t − τ ≤ τ ≤ 1`, so no velocity geometry is needed.
Route: dominate each fiber by `kernelE_setLIntegral_le_ofReal_col`, drop the mixed-bracket
velocity slot (`latticeNorm_le_mixedBracket`) keeping only `e^{-(c·λ_∞)|k−ℓ|ˢ}`; the
resulting `t`-constant dominator integrates over the length-`τ` window to `≤ 2^b·(‖k‖/‖ℓ‖)·
e^{-(c·λ_∞)|k−ℓ|ˢ}`; summing over `k` with `colWeightedTail_le` (M005.a) gives the `ℓ`-uniform
constant.  `τ = 0` is subsumed (the window `[0,0]` is null).  Companion to the large-`τ` crux
`res_col_bound_large`; the two are combined by `res_col_bound` (M005.e). -/
theorem res_col_bound_small (P : LDParameters d) {s c : ℝ} (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ ℓ : Lat d,
      resColSum P s c τ ℓ ≤ ENNReal.ofReal C := by
  have hs0 : 0 < s := by linarith
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : 0 < c * P.lamInf := mul_pos hc hlamInf
  have h2b : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
  refine ⟨2 ^ P.b * colWeightedTailConst (d := d) (c * P.lamInf) s,
      mul_nonneg h2b (colWeightedTailConst_nonneg _ _), ?_⟩
  intro τ hτ0 hτ1 ℓ
  -- Per-`k` fiber bound: `∫⁻_{[τ,2τ]} kernelE ≤ ofReal (2^b·(‖k‖/‖ℓ‖)·e^{-(c·λ_∞)|k−ℓ|ˢ})`.
  have hperk : ∀ k : Lat d,
      ∫⁻ t in Set.Icc τ (2 * τ), kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) := by
    intro k
    have hAnn : (0 : ℝ) ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) :=
      mul_nonneg h2b (div_nonneg (rmag_nonneg _) (rmag_nonneg _))
    have hDknn : (0 : ℝ) ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
        * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) :=
      mul_nonneg hAnn (Real.exp_pos _).le
    have hpt : ∀ t ∈ Set.Icc τ (2 * τ), colMajorantRes P s c τ ℓ k t
        ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by
      intro t ht
      obtain ⟨htlo, hthi⟩ := ht
      have htτ1 : t - τ ≤ 1 := by linarith
      have hlat : latMag (k.val - ℓ.val)
          ≤ mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) :=
        latticeNorm_le_mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ)
      have hrpow : latMag (k.val - ℓ.val) ^ s
          ≤ mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s :=
        Real.rpow_le_rpow (latMag_nonneg _) hlat hs0.le
      have hexp : Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by
        apply Real.exp_le_exp.mpr; nlinarith [hrpow, hβ.le]
      unfold colMajorantRes
      calc 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * 1
              * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left htτ1 hAnn) hexp (Real.exp_pos _).le
            exact mul_nonneg hAnn zero_le_one
        _ = 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
              * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by ring
    refine le_trans
      (kernelE_setLIntegral_le_ofReal_col P hc hτ0 k ℓ measurableSet_Icc (le_refl _))
      (ENNReal.ofReal_le_ofReal ?_)
    calc ∫ t in Set.Icc τ (2 * τ), colMajorantRes P s c τ ℓ k t
        ≤ ∫ _t in Set.Icc τ (2 * τ),
            (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
              * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
          setIntegral_mono_on
            ((continuous_colMajorantRes P s c τ ℓ k).integrableOn_Icc)
            (continuous_const.integrableOn_Icc) measurableSet_Icc hpt
      _ = volume.real (Set.Icc τ (2 * τ))
            * (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
              * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := by
          have hvol : volume.real (Set.Icc τ (2 * τ)) = τ := by
            rw [MeasureTheory.measureReal_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]; ring
          rw [hvol]
          exact mul_le_of_le_one_left hDknn hτ1
  -- Sum over `k` and collapse to the `ℓ`-uniform constant via M005.a.
  have hDnn : ∀ k : Lat d, (0 : ℝ) ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
      * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s) := fun k =>
    mul_nonneg (mul_nonneg h2b (div_nonneg (rmag_nonneg _) (rmag_nonneg _)))
      (Real.exp_pos _).le
  have hDsummable : Summable (fun k : Lat d =>
      2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
        * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
    ((summable_weighted_latMag_shift hβ hs0 hs1 ℓ).mul_left
      (2 ^ P.b / rmag (kvec ℓ))).congr (fun k => by ring)
  have hCW := colWeightedTail_le hβ hs0 hs1 ℓ
  calc resColSum P s c τ ℓ
      = ∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ), kernelE (Sch P s c) t τ k ℓ := rfl
    _ ≤ ∑' k : Lat d, ENNReal.ofReal (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
          * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
        ENNReal.tsum_le_tsum hperk
    _ = ENNReal.ofReal (∑' k : Lat d, 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
          * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) :=
        (ENNReal.ofReal_tsum_of_nonneg hDnn hDsummable).symm
    _ ≤ ENNReal.ofReal (2 ^ P.b * colWeightedTailConst (d := d) (c * P.lamInf) s) := by
        apply ENNReal.ofReal_le_ofReal
        calc ∑' k : Lat d, 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
                * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)
            = (2 ^ P.b / rmag (kvec ℓ)) * ∑' k : Lat d,
                (rmag (kvec k) * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s)) := by
              rw [← tsum_mul_left]; exact tsum_congr (fun k => by ring)
          _ = 2 ^ P.b * ((1 / rmag (kvec ℓ)) * ∑' k : Lat d,
                (rmag (kvec k) * Real.exp (-(c * P.lamInf) * latMag (k.val - ℓ.val) ^ s))) := by
              ring
          _ ≤ 2 ^ P.b * colWeightedTailConst (d := d) (c * P.lamInf) s :=
              mul_le_mul_of_nonneg_left hCW h2b

end LandauDamping.Echo
