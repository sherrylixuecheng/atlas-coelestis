import LandauDamping.Echo.WindowIntegral

/-!
# The corrected resonant column over [tau,2tau] (item 11)

The corrected `lem:pre-b-echo-col` development and the transposed column scalar
echo constants.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

As in `Echo/WindowIntegral.lean`, brackets carry the velocity-frequency slot in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`.  This module needed **no** proof-step change beyond that
re-typing: it works entirely through the `rmag`/`latMag` API established upstream and never
reads a coordinate.  Every bracket it estimates is the drift bracket
`⟨k−ℓ, kt−ℓτ⟩`, which is not of the on-line form `⟨k, t•k⟩`, so no `FrequencyLine` lemma
applies here.

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/ColumnResonant.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Resonant column over `[tau,2tau]` (corrected `lem:pre-b-echo-col`, item 11)

The genuinely NEW column half: transpose of the row's Steps 1-4 to the `[tau,2tau]`
window mass `resColSum`.  Comparability (`col_amplitude_comparability`) is
load-bearing (sigma to kappa in the M-region + amplitude floor). -/

/-- **(11a) Column amplitude comparability.** -/
theorem col_amplitude_comparability (τ : ℝ) (hτ : 0 < τ) (k ℓ : Lat d)
    (hres : ∃ t ∈ Set.Icc τ (2 * τ),
      rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec ℓ) * τ) :
    (99 / 200) * rmag (kvec ℓ) ≤ rmag (kvec k) ∧
      rmag (kvec k) ≤ (101 / 100) * rmag (kvec ℓ) := by
  obtain ⟨t, ⟨htlo, hthi⟩, hlt⟩ := hres
  have htpos : 0 < t := by linarith
  have hK0 : 0 ≤ rmag (kvec k) := rmag_nonneg _
  have hrev : |t * rmag (kvec k) - τ * rmag (kvec ℓ)| ≤ rmag (modeVel t k - modeVel τ ℓ) :=
    rmag_modeVel_sub_ge t τ htpos.le hτ.le k ℓ
  have hb : |t * rmag (kvec k) - τ * rmag (kvec ℓ)| < (1 / 100) * rmag (kvec ℓ) * τ :=
    lt_of_le_of_lt hrev hlt
  rw [abs_lt] at hb
  obtain ⟨hlo, hhi⟩ := hb
  refine ⟨?_, ?_⟩
  · nlinarith [hlo, hτ, hK0, mul_nonneg hK0 (show (0:ℝ) ≤ 2 * τ - t by linarith)]
  · nlinarith [hhi, hτ, hK0, mul_nonneg hK0 (sub_nonneg.mpr htlo)]

/-- **(11a helper) Column coordinate σ-lower bound.**  On the resonant core there is
a coordinate of the SUMMED index `k` with `|ℓ|/(4√d) ≤ |kⱼ|`, hence
`σ := |k_{j⋆}| ≥ |ℓ|/(4√d)`.  Transpose of `exists_coord_ge_of_resonant`: uses the
comparability lower `(99/200)|ℓ| ≤ |k|` and the pigeonhole `|k| ≤ √d·|kⱼ|`. -/
theorem col_exists_coord_ge_of_resonant (hd : 0 < d) (τ : ℝ) (hτ : 0 < τ) (k ℓ : Lat d)
    (hres : ∃ t ∈ Set.Icc τ (2 * τ),
      rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec ℓ) * τ) :
    ∃ j : Fin d, rmag (kvec ℓ) / (4 * Real.sqrt d) ≤ |(k.val j : ℝ)| := by
  obtain ⟨hlow, -⟩ := col_amplitude_comparability τ hτ k ℓ hres
  obtain ⟨j, hj⟩ := exists_coord_ge hd k
  refine ⟨j, ?_⟩
  have hL0 : 0 ≤ rmag (kvec ℓ) := rmag_nonneg _
  -- `(99/200)|ℓ| ≤ |k| ≤ √d·|kⱼ|`
  have hKj : (99 / 200) * rmag (kvec ℓ) ≤ Real.sqrt d * |(k.val j : ℝ)| := le_trans hlow hj
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * Real.sqrt d)]
  nlinarith [hKj, hL0]

/-- `σ^{-2} ≤ (4√d)²·κ^{-2}` from the looser column coordinate bound `σ ≥ κ/(4√d)`. -/
theorem sigma_inv_sq_col {κ σ : ℝ} (hd : 0 < d) (hκ : 1 ≤ κ) (hσpos : 0 < σ)
    (hσ : κ / (4 * Real.sqrt d) ≤ σ) :
    σ ^ (-2 : ℝ) ≤ (4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ) := by
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hSpos : 0 < 4 * Real.sqrt d := by positivity
  have hrwσ : σ ^ (-2 : ℝ) = (σ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrwκ : κ ^ (-2 : ℝ) = (κ ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hκpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrwσ, hrwκ]
  have hσ2 : (0 : ℝ) < σ ^ 2 := by positivity
  have hκ2 : (0 : ℝ) < κ ^ 2 := by positivity
  have hκSσ := (div_le_iff₀ hSpos).mp hσ
  have key : κ ^ 2 ≤ (4 * Real.sqrt d) ^ 2 * σ ^ 2 := by
    nlinarith [hκSσ, hκpos.le, mul_nonneg hSpos.le hσpos.le]
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hσ2 hκ2, one_mul]
  linarith [key]

/-- Column echo-near region: drift length `t − τ ≤ n τ/(2σ)` (fixed source time `τ`). -/
def RegionNcol (τ n σ : ℝ) : Set ℝ := {t | t - τ ≤ n * τ / (2 * σ)}

/-- Column echo-main region: drift length `t − τ > n τ/(2σ)`. -/
def RegionMcol (τ n σ : ℝ) : Set ℝ := {t | n * τ / (2 * σ) < t - τ}

theorem measurableSet_RegionNcol (τ n σ : ℝ) : MeasurableSet (RegionNcol τ n σ) :=
  measurableSet_le (measurable_id.sub measurable_const) measurable_const

theorem measurableSet_RegionMcol (τ n σ : ℝ) : MeasurableSet (RegionMcol τ n σ) :=
  measurableSet_lt measurable_const (measurable_id.sub measurable_const)

/-- **The column scalar echo integrand**, a function of the OUTPUT time `t` over the
window `[τ,2τ]` (transpose of `echoScalarG`).  The amplitude `A` is a constant
(instantiated by the `t`-independent floor `A₀ = (99/200)|ℓ|τ ≤ ⟨k,kt⟩`); the drift
is `t − τ`, the coordinate decay `exp(-(c·λ_∞/d)·⟨kj−ℓj, kj t − ℓj τ⟩ˢ)`, and the
gain `exp((λ(t) − λ(τ))·Aˢ)` (now a function of `t` via `λ(t)`). -/
noncomputable def echoColScalarG (P : LDParameters d) (s c τ : ℝ)
    (ratioAmp kj ℓj A : ℝ) (t : ℝ) : ℝ :=
  ratioAmp * (t - τ)
    * Real.exp (-(c * P.lamInf / (d : ℝ)) * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
    * Real.exp ((lam P t - lam P τ) * A ^ s)

theorem echoColScalarG_nonneg (P : LDParameters d) (s c τ : ℝ)
    (ratioAmp kj ℓj A : ℝ) (hamp : 0 ≤ ratioAmp) {t : ℝ} (hτt : τ ≤ t) :
    0 ≤ echoColScalarG P s c τ ratioAmp kj ℓj A t := by
  unfold echoColScalarG
  exact mul_nonneg (mul_nonneg (mul_nonneg hamp (by linarith)) (Real.exp_pos _).le)
    (Real.exp_pos _).le

theorem continuous_echoColScalarG (P : LDParameters d) (s c τ : ℝ)
    (ratioAmp kj ℓj A : ℝ) :
    Continuous (fun t : ℝ => echoColScalarG P s c τ ratioAmp kj ℓj A t) := by
  have hbase : Continuous (fun t : ℝ => coordBracket (kj - ℓj) (kj * t - ℓj * τ)) := by
    unfold coordBracket
    exact (continuous_const.add
      (((continuous_const.mul continuous_id).sub continuous_const).pow 2)).sqrt
  have hcb : Continuous (fun t : ℝ =>
      coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s) :=
    hbase.rpow_const (fun t => Or.inl (by
      have : (0 : ℝ) < coordBracket (kj - ℓj) (kj * t - ℓj * τ) := by
        unfold coordBracket; exact Real.sqrt_pos.mpr (by positivity)
      exact this.ne'))
  have hexp1 : Continuous (fun t : ℝ =>
      Real.exp (-(c * P.lamInf / (d : ℝ))
        * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)) :=
    (continuous_const.mul hcb).rexp
  have hexp2 : Continuous (fun t : ℝ => Real.exp ((lam P t - lam P τ) * A ^ s)) :=
    (((continuous_lam P).sub continuous_const).mul continuous_const).rexp
  unfold echoColScalarG
  exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul hexp1).mul hexp2

theorem integrableOn_echoColScalarG (P : LDParameters d) (s c τ : ℝ)
    (ratioAmp kj ℓj A : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => echoColScalarG P s c τ ratioAmp kj ℓj A t)
      (Set.Icc τ (2 * τ)) :=
  (continuous_echoColScalarG P s c τ ratioAmp kj ℓj A).integrableOn_Icc

/-- **(11b core) Column X-lower bound** (transpose of `echo_X_lower_bound`).  The gain
exponent `X = (λ(τ)−λ(t))·Aˢ` with `A ≥ (99/200)κτ` (comparability + `t ≥ τ`) and the
timegap denominator `⟨τ⟩ᵃ⟨t⟩ ≤ (√2τ)ᵃ·(2√2τ)` (window `t ≤ 2τ`) is bounded below by
`CONST·(σw)·κ^{s−1}·τ^{s−1−a}`.  Comparability enters through `hσ' : σ ≤ (101/100)κ`
(the `κ^s = κ·κ^{s−1} ≥ (100/101)σ·κ^{s−1}` trade). -/
theorem col_echo_X_lower_bound {s a τ κ σ w A Jτ Jt Pa Pd lamdiff : ℝ}
    (hs0 : 0 < s) (ha : 0 < a) (hτ : 1 ≤ τ) (hκ : 1 ≤ κ) (hσpos : 0 < σ)
    (hσ' : σ ≤ (101 / 100) * κ) (hA : (99 / 200) * κ * τ ≤ A)
    (hw : 0 < w) (hPa : 0 < Pa) (hPd : 0 < Pd)
    (hJτpos : 0 < Jτ) (hJtpos : 0 < Jt)
    (hJτ : Jτ ≤ Real.sqrt 2 * τ) (hJt : Jt ≤ 2 * Real.sqrt 2 * τ)
    (hG : (Pa * Pd / 4) * w / (Jτ ^ a * Jt) ≤ lamdiff) :
    (Pa * Pd / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
        * ((2 : ℝ) * (Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
        * κ ^ (s - 1) * τ ^ (s - 1 - a)
      ≤ lamdiff * A ^ s := by
  have hτpos : 0 < τ := by linarith
  have hκpos : 0 < κ := by linarith
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hAlb0 : 0 ≤ (99 / 200 : ℝ) * κ * τ := by positivity
  have hnum : 0 ≤ (Pa * Pd / 4) * w := by positivity
  have hDpos : 0 < Jτ ^ a * Jt := by positivity
  have hG0 : 0 ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) := by positivity
  have hlam0 : 0 ≤ lamdiff := le_trans hG0 hG
  have hAs : ((99 / 200 : ℝ) * κ * τ) ^ s ≤ A ^ s := Real.rpow_le_rpow hAlb0 hA hs0.le
  set Dub : ℝ := (Real.sqrt 2 * τ) ^ a * (2 * Real.sqrt 2 * τ) with hDub
  have hDubpos : 0 < Dub := by rw [hDub]; positivity
  have hDle : Jτ ^ a * Jt ≤ Dub := by
    rw [hDub]
    exact mul_le_mul (Real.rpow_le_rpow hJτpos.le hJτ ha.le) hJt hJtpos.le (by positivity)
  have hDub_eq : Dub = 2 * (Real.sqrt 2) ^ (a + 1) * τ ^ (a + 1) := by
    rw [hDub, Real.mul_rpow hs2.le hτpos.le, Real.rpow_add hs2, Real.rpow_add hτpos,
      Real.rpow_one, Real.rpow_one]; ring
  have hAsnn : 0 ≤ A ^ s := le_trans (Real.rpow_nonneg hAlb0 s) hAs
  have step4 : (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * A ^ s ≤ lamdiff * A ^ s :=
    mul_le_mul_of_nonneg_right hG hAsnn
  have step3 : (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * ((99 / 200 : ℝ) * κ * τ) ^ s
      ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * A ^ s :=
    mul_le_mul_of_nonneg_left hAs hG0
  have step2 : (Pa * Pd / 4) * w / Dub * ((99 / 200 : ℝ) * κ * τ) ^ s
      ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * ((99 / 200 : ℝ) * κ * τ) ^ s := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hAlb0 s)
    exact div_le_div_of_nonneg_left hnum hDpos hDle
  have step1 : (Pa * Pd / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
        * ((2 : ℝ) * (Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
        * κ ^ (s - 1) * τ ^ (s - 1 - a)
      ≤ (Pa * Pd / 4) * w / Dub * ((99 / 200 : ℝ) * κ * τ) ^ s := by
    rw [show (Pa * Pd / 4) * w / Dub * ((99 / 200 : ℝ) * κ * τ) ^ s
          = ((Pa * Pd / 4) * w * ((99 / 200 : ℝ) * κ * τ) ^ s) / Dub from by ring,
        le_div_iff₀ hDubpos, hDub_eq,
        Real.mul_rpow (by positivity) hτpos.le, Real.mul_rpow (by norm_num) hκpos.le]
    have hS2 : (0 : ℝ) < (Real.sqrt 2) ^ (a + 1) := Real.rpow_pos_of_pos hs2 _
    have Eκ : κ ^ s = κ ^ (s - 1) * κ := by
      rw [show κ ^ s = κ ^ (s - 1) * κ ^ (1 : ℝ) from by rw [← Real.rpow_add hκpos]; ring_nf,
        Real.rpow_one]
    have Eτ : τ ^ s = τ ^ (s - 1 - a) * τ ^ (a + 1) := by
      rw [← Real.rpow_add hτpos]; ring_nf
    have hKa : 0 < κ ^ (s - 1) := Real.rpow_pos_of_pos hκpos _
    have hσk : (100 / 101 : ℝ) * σ ≤ κ := by linarith
    have hS2ne : (Real.sqrt 2) ^ (a + 1) ≠ 0 := hS2.ne'
    have lhs_eq : (Pa * Pd / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
          * ((2 : ℝ) * (Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
          * κ ^ (s - 1) * τ ^ (s - 1 - a) * (2 * (Real.sqrt 2) ^ (a + 1) * τ ^ (a + 1))
        = (Pa * Pd / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s * σ * w
          * κ ^ (s - 1) * (τ ^ (s - 1 - a) * τ ^ (a + 1)) := by
      field_simp
    rw [lhs_eq, ← Eτ, Eκ]
    have hbase : 0 ≤ (Pa * Pd / 4) * ((99 : ℝ) / 200) ^ s * w * κ ^ (s - 1) * τ ^ s := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hσk hbase, hKa, Real.rpow_pos_of_pos hτpos s]
  calc (Pa * Pd / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
          * ((2 : ℝ) * (Real.sqrt 2) ^ (a + 1))⁻¹ * (σ * w)
          * κ ^ (s - 1) * τ ^ (s - 1 - a)
      ≤ (Pa * Pd / 4) * w / Dub * ((99 / 200 : ℝ) * κ * τ) ^ s := step1
    _ ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * ((99 / 200 : ℝ) * κ * τ) ^ s := step2
    _ ≤ (Pa * Pd / 4) * w / (Jτ ^ a * Jt) * A ^ s := step3
    _ ≤ lamdiff * A ^ s := step4

/-! ### Column scalar echo constants (transpose, with `(4√d)` and column `c₂`). -/

/-- Column diagonal (`n = 0`) constant `(100/99)·(4√d)²·echoConstD(c·λ_∞/d) s`, for the
**resonant** column window `t ∈ [τ,2τ]` (this whole section transposes the row's Steps 1-4 to
that window; the far tail `[2τ,∞)` is handled in `Echo/WindowIntegral.lean`). -/
noncomputable def echoColE0Const (P : LDParameters d) (s c : ℝ) : ℝ :=
  (100 / 99) * (4 * Real.sqrt d) ^ 2 * echoConstD (c * P.lamInf / (d : ℝ)) s

theorem echoColE0Const_nonneg (P : LDParameters d) (s c : ℝ) : 0 ≤ echoColE0Const P s c := by
  unfold echoColE0Const
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (echoConstD_nonneg _ _)

/-- Column region-N constant `(100/99)·(1/8)·(4√d)²·echoRegionNC1²`, for the **resonant**
column window `t ∈ [τ,2τ]`. -/
noncomputable def echoColRegionNConst (P : LDParameters d) (s c : ℝ) : ℝ :=
  (100 / 99) * (1 / 8) * (4 * Real.sqrt d) ^ 2 * echoRegionNC1 P s c ^ 2

theorem echoColRegionNConst_nonneg (P : LDParameters d) (s c : ℝ) :
    0 ≤ echoColRegionNConst P s c := by unfold echoColRegionNConst; positivity

/-- Column region-M constant, with column `c₂ = (a·δ/4)·(100/101)·(99/200)ˢ·(2(√2)^{a+1})⁻¹`,
for the **resonant** column window `t ∈ [τ,2τ]`. -/
noncomputable def echoColRegionMConst (P : LDParameters d) (s c : ℝ) : ℝ :=
  (100 / 99)
    * (echoAlpha s P.a ^ echoAlpha s P.a * Real.exp (-echoAlpha s P.a))
    * ((P.a * P.delta / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
        * ((2 : ℝ) * (Real.sqrt 2) ^ (P.a + 1))⁻¹) ^ (-echoAlpha s P.a)
    * echoConstM (c * P.lamInf / (d : ℝ) / 2) s
    * (1 / 2 : ℝ) ^ (1 - echoAlpha s P.a)
    * (4 * Real.sqrt d) ^ 2

theorem echoColRegionMConst_nonneg (P : LDParameters d) (s c : ℝ)
    (hα : 0 ≤ echoAlpha s P.a) : 0 ≤ echoColRegionMConst P s c := by
  unfold echoColRegionMConst
  have hc₂ : (0 : ℝ) < (P.a * P.delta / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
      * ((2 : ℝ) * (Real.sqrt 2) ^ (P.a + 1))⁻¹ := by
    have h1 : (0:ℝ) < P.a * P.delta / 4 := div_pos (mul_pos P.ha_lo P.hdelta) (by norm_num)
    have h2 : (0:ℝ) < ((99 : ℝ) / 200) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : (0:ℝ) < ((2 : ℝ) * (Real.sqrt 2) ^ (P.a + 1))⁻¹ := by positivity
    positivity
  have hCpoly : (0 : ℝ) ≤ echoAlpha s P.a ^ echoAlpha s P.a * Real.exp (-echoAlpha s P.a) :=
    mul_nonneg (Real.rpow_nonneg hα _) (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) hCpoly) (Real.rpow_nonneg hc₂.le _)) (echoConstM_nonneg _ _))
    (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)

/-- The column mode-uniform scalar echo constant `C_⋆^col = C_E0 + C_N + C_M` of the
**resonant** column window `t ∈ [τ,2τ]`. -/
noncomputable def echoColScalarConst (P : LDParameters d) (s c : ℝ) : ℝ :=
  echoColE0Const P s c + echoColRegionNConst P s c + echoColRegionMConst P s c

theorem echoColScalarConst_nonneg (P : LDParameters d) (s c : ℝ)
    (hα : 0 ≤ echoAlpha s P.a) : 0 ≤ echoColScalarConst P s c := by
  unfold echoColScalarConst
  have h1 := echoColE0Const_nonneg P s c
  have h2 := echoColRegionNConst_nonneg P s c
  have h3 := echoColRegionMConst_nonneg P s c hα
  linarith

/-- **(11b, E0 case) Column diagonal scalar bound** (`kj = ℓj`, transpose of
`echo_bound_E0`).  Drop gain, cap amplitude, `σ(t−τ) ≤ ⟨0,·⟩`, shift `u=t−τ` and
scale `y=σu` over `[τ,2τ]→[0,στ]`, enlarge to `[0,∞)`, `σ⁻² ≤ (4√d)²κ⁻²`, threshold. -/
theorem echo_col_bound_E0 (hd : 0 < d) (P : LDParameters d)
    {s a c τ κ σ kj ℓj A ratioAmp : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (hτ : 1 ≤ τ) (hκ : 1 ≤ κ) (hσ : κ / (4 * Real.sqrt d) ≤ σ) (hσpos : 0 < σ)
    (hamp : 0 ≤ ratioAmp) (hratio : ratioAmp ≤ 100 / 99) (hA : (99 / 200) * κ * τ ≤ A)
    (hℓj : |ℓj| = σ) (hkj : kj = ℓj) :
    ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ echoColE0Const P s c * κ ^ ((1 - s) * echoAlpha s a - 2) := by
  subst kj
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set β : ℝ := c * P.lamInf / (d : ℝ) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hs0 : 0 < s := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hτpos : 0 < τ := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hσne : σ ≠ 0 := hσpos.ne'
  set g : ℝ → ℝ := fun y => y * Real.exp (-β * y ^ s) with hg
  set F : ℝ → ℝ := fun u => u * Real.exp (-β * (σ * u) ^ s) with hF
  have hinner : Continuous (fun u : ℝ => (σ * u) ^ s) :=
    (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr hs0.le)
  have hFcont : Continuous F := by
    simp only [hF]; exact continuous_id.mul ((continuous_const.mul hinner).rexp)
  -- (Step I) pointwise bound on the window: drop gain, cap amplitude, diagonal decay.
  have hpt : ∀ t ∈ Set.Icc τ (2 * τ),
      echoColScalarG P s c τ ratioAmp ℓj ℓj A t ≤ (100 / 99) * F (t - τ) := by
    intro t ht
    obtain ⟨htlo, hthi⟩ := ht
    have htpos : 0 < t := by linarith
    have htmτ : 0 ≤ t - τ := by linarith
    have hσ2 : σ ^ 2 = ℓj ^ 2 := by rw [← hℓj, sq_abs]
    have hcbge : σ * (t - τ) ≤ coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) := by
      unfold coordBracket
      rw [← Real.sqrt_sq (mul_nonneg hσpos.le htmτ)]
      apply Real.sqrt_le_sqrt
      have harg : ℓj * t - ℓj * τ = ℓj * (t - τ) := by ring
      rw [harg]
      have hsq : (σ * (t - τ)) ^ 2 = (ℓj * (t - τ)) ^ 2 := by rw [mul_pow, mul_pow, hσ2]
      rw [hsq]; nlinarith [sq_nonneg (ℓj - ℓj)]
    have hrpow : (σ * (t - τ)) ^ s ≤ coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s :=
      Real.rpow_le_rpow (mul_nonneg hσpos.le htmτ) hcbge hs0.le
    have hexpdecay : Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s)
        ≤ Real.exp (-β * (σ * (t - τ)) ^ s) := by
      apply Real.exp_le_exp.mpr; rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hrpow hβpos.le)
    have hgain : Real.exp ((lam P t - lam P τ) * A ^ s) ≤ 1 :=
      gain_le_one P s t τ A (by linarith) hτ0 htlo hA0
    simp only [echoColScalarG]
    rw [← hβdef]; simp only [hF]
    calc ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s)
            * Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s) * 1 := by
          apply mul_le_mul_of_nonneg_left hgain
          exact mul_nonneg (mul_nonneg hamp htmτ) (Real.exp_pos _).le
      _ = ratioAmp
            * ((t - τ) * Real.exp (-β * coordBracket (ℓj - ℓj) (ℓj * t - ℓj * τ) ^ s)) := by ring
      _ ≤ ratioAmp * ((t - τ) * Real.exp (-β * (σ * (t - τ)) ^ s)) := by
          apply mul_le_mul_of_nonneg_left _ hamp
          exact mul_le_mul_of_nonneg_left hexpdecay htmτ
      _ ≤ 100 / 99 * ((t - τ) * Real.exp (-β * (σ * (t - τ)) ^ s)) := by
          apply mul_le_mul_of_nonneg_right hratio
          exact mul_nonneg htmτ (Real.exp_pos _).le
  have hstep2 : ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ ratioAmp ℓj ℓj A t
      ≤ ∫ t in Set.Icc τ (2 * τ), (100 / 99) * F (t - τ) := by
    refine setIntegral_mono_on (integrableOn_echoColScalarG P s c τ ratioAmp ℓj ℓj A) ?_
      measurableSet_Icc hpt
    exact (continuous_const.mul (hFcont.comp (continuous_id.sub continuous_const))).integrableOn_Icc
  -- (Step III) shift `u = t − τ`, scale `y = σ u`
  have hCoV : ∫ t in Set.Icc τ (2 * τ), F (t - τ)
      = σ⁻¹ * σ⁻¹ * ∫ y in (0 : ℝ)..(σ * τ), g y := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : τ ≤ 2 * τ),
      intervalIntegral.integral_comp_sub_right F τ, sub_self,
      show 2 * τ - τ = τ from by ring]
    rw [show (∫ x in (0 : ℝ)..τ, F x) = ∫ x in (0 : ℝ)..τ, σ⁻¹ * g (σ * x) from
      intervalIntegral.integral_congr (fun x _ => by
        have hxeq : σ⁻¹ * (σ * x * Real.exp (-β * (σ * x) ^ s))
            = x * Real.exp (-β * (σ * x) ^ s) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hσne, one_mul]
        simp only [hF, hg]; exact hxeq.symm)]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left g hσne, mul_zero, smul_eq_mul, ← mul_assoc]
  have hgint : IntegrableOn g (Set.Ici 0) := by
    rw [hg]; exact integrableOn_Ici_id_mul_exp_neg_rpow hβpos hs0
  have hJbound : ∫ y in (0 : ℝ)..(σ * τ), g y ≤ echoConstD β s := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ σ * τ)]
    have hle : ∫ y in Set.Ioc (0 : ℝ) (σ * τ), g y ≤ ∫ y in Set.Ici (0 : ℝ), g y := by
      refine setIntegral_mono_set hgint ?_
        (Filter.EventuallySubset.of_subset (fun y hy => hy.1.le))
      exact (ae_restrict_iff' measurableSet_Ici).mpr
        (Filter.Eventually.of_forall
          (fun y hy => mul_nonneg (Set.mem_Ici.mp hy) (Real.exp_pos _).le))
    calc ∫ y in Set.Ioc (0 : ℝ) (σ * τ), g y
        ≤ ∫ y in Set.Ici (0 : ℝ), g y := hle
      _ = echoConstD β s := by simp only [echoConstD, hg]
  have hσinv2 : σ⁻¹ * σ⁻¹ = σ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_two, mul_inv]
  have hCDnn : 0 ≤ echoConstD β s := echoConstD_nonneg β s
  have hcoefnn : 0 ≤ 100 / 99 * (4 * Real.sqrt d) ^ 2 * echoConstD β s :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCDnn
  have hfin : 100 / 99 * (σ⁻¹ * σ⁻¹ * echoConstD β s)
      ≤ 100 / 99 * (4 * Real.sqrt d) ^ 2 * echoConstD β s * κ ^ ((1 - s) * echoAlpha s a - 2) := by
    calc 100 / 99 * (σ⁻¹ * σ⁻¹ * echoConstD β s)
        = 100 / 99 * (σ ^ (-2 : ℝ) * echoConstD β s) := by rw [hσinv2]
      _ ≤ 100 / 99 * ((4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ) * echoConstD β s) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right (sigma_inv_sq_col hd hκ hσpos hσ) hCDnn
      _ = 100 / 99 * (4 * Real.sqrt d) ^ 2 * echoConstD β s * κ ^ (-2 : ℝ) := by ring
      _ ≤ 100 / 99 * (4 * Real.sqrt d) ^ 2 * echoConstD β s
            * κ ^ ((1 - s) * echoAlpha s a - 2) :=
          mul_le_mul_of_nonneg_left (echo_kappa_neg2_le hs1 ha ha' hκ) hcoefnn
  calc ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ ratioAmp ℓj ℓj A t
      ≤ ∫ t in Set.Icc τ (2 * τ), (100 / 99) * F (t - τ) := hstep2
    _ = 100 / 99 * ∫ t in Set.Icc τ (2 * τ), F (t - τ) := by rw [MeasureTheory.integral_const_mul]
    _ = 100 / 99 * (σ⁻¹ * σ⁻¹ * ∫ y in (0 : ℝ)..(σ * τ), g y) := by rw [hCoV]
    _ ≤ 100 / 99 * (σ⁻¹ * σ⁻¹ * echoConstD β s) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left hJbound
        exact mul_nonneg (inv_nonneg.mpr hσpos.le) (inv_nonneg.mpr hσpos.le)
    _ ≤ 100 / 99 * (4 * Real.sqrt d) ^ 2 * echoConstD β s
          * κ ^ ((1 - s) * echoAlpha s a - 2) := hfin
    _ = echoColE0Const P s c * κ ^ ((1 - s) * echoAlpha s a - 2) := by
        unfold echoColE0Const; rw [hβdef]

/-- **(11b, N case) Column echo-near scalar bound** on the **resonant** column window
`t ∈ [τ,2τ]` (transpose of the row's `echo_bound_regionN`).
Drop gain; reverse-triangle at `t=τ` (reference `|w|=nτ`, `|Δw|=σ(t−τ)≤nτ/2`) gives
`coordBracket ≥ nτ/2`; drift integral `≤ L²/2` with `L=nτ/(2σ)`; `(nτ)²` absorbed by
`self_le_const_mul_exp_rpow`; `(nτ/2)ˢ ≥ ½nˢ`; `σ⁻² ≤ (4√d)²κ⁻²`.  `σ := |kj|`. -/
theorem echo_col_bound_regionN (hd : 0 < d) (P : LDParameters d)
    {s a c τ κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (hτ : 1 ≤ τ) (hκ : 1 ≤ κ) (hσ : κ / (4 * Real.sqrt d) ≤ σ) (hσpos : 0 < σ)
    (hamp : 0 ≤ ratioAmp) (hratio : ratioAmp ≤ 100 / 99) (hA : (99 / 200) * κ * τ ≤ A)
    (hkj : |kj| = σ) (hn1 : 1 ≤ n) (hn' : n = |kj - ℓj|) :
    ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ, echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ echoColRegionNConst P s c * κ ^ (-2 : ℝ)
        * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set β : ℝ := c * P.lamInf / (d : ℝ) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hs0 : 0 < s := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hτpos : 0 < τ := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hσne : σ ≠ 0 := hσpos.ne'
  have hnpos : 0 < n := by linarith
  have hnτ1 : 1 ≤ n * τ :=
    by nlinarith [mul_nonneg (show (0:ℝ) ≤ n - 1 by linarith) (show (0:ℝ) ≤ τ - 1 by linarith)]
  have hnτ0 : 0 ≤ n * τ := by positivity
  have hc'' : c * P.lamInf / (4 * (d : ℝ)) = β / 4 := by rw [hβdef]; ring
  obtain ⟨hC₁, hself⟩ := echoRegionNC1_spec P s c hd hs0 hc
  rw [← hβdef] at hself
  set C₁ : ℝ := echoRegionNC1 P s c with hC₁def
  show ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ, echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ (100 / 99) * (1 / 8) * (4 * Real.sqrt d) ^ 2 * C₁ ^ 2 * κ ^ (-2 : ℝ)
        * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)
  rw [hc'']
  set L : ℝ := n * τ / (2 * σ) with hLdef
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hSmeas : MeasurableSet (Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ) :=
    measurableSet_Icc.inter (measurableSet_RegionNcol τ n σ)
  have hSsub : Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ ⊆ Set.Icc τ (2 * τ) := Set.inter_subset_left
  have hpt : ∀ t ∈ Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ,
      echoColScalarG P s c τ ratioAmp kj ℓj A t
        ≤ (100 / 99) * Real.exp (-β * (n * τ / 2) ^ s) * (t - τ) := by
    intro t ht
    simp only [Set.mem_inter_iff, Set.mem_Icc, RegionNcol, Set.mem_setOf_eq] at ht
    obtain ⟨⟨htlo, hthi⟩, hregN⟩ := ht
    have htpos : 0 < t := by linarith
    have htmτ : 0 ≤ t - τ := by linarith
    have hab : σ * (t - τ) ≤ n * τ / 2 := by
      have h := mul_le_mul_of_nonneg_left hregN hσpos.le
      calc σ * (t - τ) ≤ σ * (n * τ / (2 * σ)) := h
        _ = n * τ / 2 := by field_simp
    -- reference at `t = τ`: `|w(τref)| = nτ`, `|Δw| = σ(t−τ)`
    have habsdiff : |(kj * τ - ℓj * τ) - (kj * t - ℓj * τ)| = σ * (t - τ) := by
      have hdiff : (kj * τ - ℓj * τ) - (kj * t - ℓj * τ) = kj * (τ - t) := by ring
      rw [hdiff, abs_mul, hkj, abs_of_nonpos (by linarith : τ - t ≤ 0)]; ring
    have habsref : |kj * τ - ℓj * τ| = n * τ := by
      have hfac : kj * τ - ℓj * τ = (kj - ℓj) * τ := by ring
      rw [hfac, abs_mul, ← hn', abs_of_nonneg hτ0]
    have hrev : n * τ / 2 ≤ |kj * t - ℓj * τ| := by
      have h := abs_sub_abs_le_abs_sub (kj * τ - ℓj * τ) (kj * t - ℓj * τ)
      rw [habsref, habsdiff] at h
      linarith
    have hcb_ge_abs : |kj * t - ℓj * τ| ≤ coordBracket (kj - ℓj) (kj * t - ℓj * τ) := by
      unfold coordBracket
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (kj - ℓj)]
    have hcb_ge : n * τ / 2 ≤ coordBracket (kj - ℓj) (kj * t - ℓj * τ) := le_trans hrev hcb_ge_abs
    have hrpow : (n * τ / 2) ^ s ≤ coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s :=
      Real.rpow_le_rpow (by positivity) hcb_ge hs0.le
    have hexpdecay : Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
        ≤ Real.exp (-β * (n * τ / 2) ^ s) := by
      apply Real.exp_le_exp.mpr; rw [neg_mul, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hrpow hβpos.le)
    have hgain : Real.exp ((lam P t - lam P τ) * A ^ s) ≤ 1 :=
      gain_le_one P s t τ A (by linarith) hτ0 htlo hA0
    simp only [echoColScalarG]
    rw [← hβdef]
    calc ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
            * Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ ratioAmp * (t - τ)
            * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s) * 1 := by
          apply mul_le_mul_of_nonneg_left hgain
          exact mul_nonneg (mul_nonneg hamp htmτ) (Real.exp_pos _).le
      _ = ratioAmp
            * ((t - τ) * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)) := by ring
      _ ≤ ratioAmp * ((t - τ) * Real.exp (-β * (n * τ / 2) ^ s)) := by
          apply mul_le_mul_of_nonneg_left _ hamp
          exact mul_le_mul_of_nonneg_left hexpdecay htmτ
      _ ≤ 100 / 99 * ((t - τ) * Real.exp (-β * (n * τ / 2) ^ s)) := by
          apply mul_le_mul_of_nonneg_right hratio
          exact mul_nonneg htmτ (Real.exp_pos _).le
      _ = 100 / 99 * Real.exp (-β * (n * τ / 2) ^ s) * (t - τ) := by ring
  have hstep2 : ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ,
        echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ,
          (100 / 99) * Real.exp (-β * (n * τ / 2) ^ s) * (t - τ) := by
    refine setIntegral_mono_on ?_ ?_ hSmeas hpt
    · exact (integrableOn_echoColScalarG P s c τ ratioAmp kj ℓj A).mono_set hSsub
    · exact ((continuous_const.mul (continuous_id.sub continuous_const)).integrableOn_Icc).mono_set
        hSsub
  have hInt : ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ, (t - τ) ≤ L ^ 2 / 2 := by
    have hsub2 : Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ ⊆ Set.Icc τ (τ + L) := by
      intro t ht
      simp only [Set.mem_inter_iff, Set.mem_Icc, RegionNcol, Set.mem_setOf_eq] at ht
      obtain ⟨⟨htlo, hthi⟩, hregN⟩ := ht
      refine ⟨htlo, ?_⟩
      have : t - τ ≤ L := by rw [hLdef]; exact hregN
      linarith
    have hIntegrable : IntegrableOn (fun t => t - τ) (Set.Icc τ (τ + L)) :=
      (continuous_id.sub continuous_const).integrableOn_Icc
    have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc τ (τ + L))] (fun t => t - τ) :=
      (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall (fun t ht => (by linarith [ht.1] : (0 : ℝ) ≤ t - τ)))
    have hmono := setIntegral_mono_set hIntegrable hnonneg
      (Filter.EventuallySubset.of_subset hsub2)
    have hcompute : ∫ t in Set.Icc τ (τ + L), (t - τ) = L ^ 2 / 2 := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : τ ≤ τ + L),
        intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
          intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    linarith [hmono, hcompute]
  have hpoly : (n * τ) ^ 2 * Real.exp (-β * (n * τ / 2) ^ s)
      ≤ C₁ ^ 2 * Real.exp (-(β / 2) * (n * τ / 2) ^ s) := by
    have hyself : n * τ ≤ C₁ * Real.exp ((β / (4 * (2 : ℝ) ^ s)) * (n * τ) ^ s) :=
      hself (n * τ) hnτ1
    set ρ : ℝ := β / (4 * (2 : ℝ) ^ s) with hρ
    have h2s : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
    have hsq : (n * τ) ^ 2 ≤ (C₁ * Real.exp (ρ * (n * τ) ^ s)) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hnτ0 hyself
    have hrhs : (C₁ * Real.exp (ρ * (n * τ) ^ s)) ^ 2
        = C₁ ^ 2 * Real.exp (2 * ρ * (n * τ) ^ s) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hys : (n * τ) ^ s = (2 : ℝ) ^ s * (n * τ / 2) ^ s := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
    have hcoef : 2 * ρ * (n * τ) ^ s = (β / 2) * (n * τ / 2) ^ s := by
      rw [hys, hρ]; field_simp; ring
    rw [hrhs, hcoef] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-β * (n * τ / 2) ^ s)).le
    refine le_trans hmul (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexpred : Real.exp (-(β / 2) * (n * τ / 2) ^ s) ≤ Real.exp (-(β / 4) * n ^ s) := by
    have hkey : (β / 4) * n ^ s ≤ (β / 2) * (n * τ / 2) ^ s := by
      have h1 : (n / 2) ^ s ≤ (n * τ / 2) ^ s :=
        Real.rpow_le_rpow (by positivity)
          (by nlinarith [mul_nonneg hnpos.le (show (0:ℝ) ≤ τ - 1 by linarith)]) hs0.le
      have h2 : (n / 2) ^ s = n ^ s * ((1 : ℝ) / 2) ^ s := by
        rw [← Real.mul_rpow hnpos.le (by norm_num)]; congr 1; ring
      have h3 : (1 : ℝ) / 2 ≤ ((1 : ℝ) / 2) ^ s := by
        calc (1 : ℝ) / 2 = ((1 : ℝ) / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ ≤ ((1 : ℝ) / 2) ^ s := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs1
      have hns0 : 0 ≤ n ^ s := Real.rpow_nonneg hnpos.le s
      have hstep : n ^ s * (1 / 2) ≤ (n * τ / 2) ^ s := by
        calc n ^ s * (1 / 2) ≤ n ^ s * ((1 : ℝ) / 2) ^ s := mul_le_mul_of_nonneg_left h3 hns0
          _ = (n / 2) ^ s := h2.symm
          _ ≤ (n * τ / 2) ^ s := h1
      calc (β / 4) * n ^ s = (β / 2) * (n ^ s * (1 / 2)) := by ring
        _ ≤ (β / 2) * (n * τ / 2) ^ s := mul_le_mul_of_nonneg_left hstep (by linarith)
    apply Real.exp_le_exp.mpr; rw [neg_mul, neg_mul]; exact neg_le_neg hkey
  have hpe : (n * τ) ^ 2 * Real.exp (-β * (n * τ / 2) ^ s)
      ≤ C₁ ^ 2 * Real.exp (-(β / 4) * n ^ s) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hexpred (by positivity))
  have hσinv2 : (1 : ℝ) / σ ^ 2 = σ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hLval : L ^ 2 / 2 = (n * τ) ^ 2 / (8 * σ ^ 2) := by rw [hLdef]; field_simp; ring
  calc ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ, echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ,
          (100 / 99) * Real.exp (-β * (n * τ / 2) ^ s) * (t - τ) := hstep2
    _ = (100 / 99) * Real.exp (-β * (n * τ / 2) ^ s)
          * ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ, (t - τ) := by
        rw [MeasureTheory.integral_const_mul]
    _ ≤ (100 / 99) * Real.exp (-β * (n * τ / 2) ^ s) * (L ^ 2 / 2) := by
        apply mul_le_mul_of_nonneg_left hInt; positivity
    _ = (100 / 99) * Real.exp (-β * (n * τ / 2) ^ s) * ((n * τ) ^ 2 / (8 * σ ^ 2)) := by rw [hLval]
    _ = (100 / 99) * (1 / 8) * (1 / σ ^ 2)
          * ((n * τ) ^ 2 * Real.exp (-β * (n * τ / 2) ^ s)) := by ring
    _ ≤ (100 / 99) * (1 / 8) * (1 / σ ^ 2)
          * (C₁ ^ 2 * Real.exp (-(β / 4) * n ^ s)) := by
        apply mul_le_mul_of_nonneg_left hpe; positivity
    _ = (100 / 99) * (1 / 8) * C₁ ^ 2 * (1 / σ ^ 2) * Real.exp (-(β / 4) * n ^ s) := by ring
    _ = (100 / 99) * (1 / 8) * C₁ ^ 2 * σ ^ (-2 : ℝ) * Real.exp (-(β / 4) * n ^ s) := by
        rw [hσinv2]
    _ ≤ (100 / 99) * (1 / 8) * C₁ ^ 2 * ((4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ))
          * Real.exp (-(β / 4) * n ^ s) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (sigma_inv_sq_col hd hκ hσpos hσ) (by positivity)
    _ = (100 / 99) * (1 / 8) * (4 * Real.sqrt d) ^ 2 * C₁ ^ 2 * κ ^ (-2 : ℝ)
          * Real.exp (-(β / 4) * n ^ s) := by ring

/-- **(11b, M case) Column echo-main scalar bound** on the **resonant** column window
`t ∈ [τ,2τ]` (transpose of the row's `echo_bound_regionM`).
Keep the gain; `col_echo_X_lower_bound` gives `X ≥ c₂·v·κ^{s−1}·τ^{s−1−a}`
(`v=σ(t−τ)`, `κ=|ℓ|`, comparability feeding `σ≤(101/100)κ`); poly-convert; cap
`v^{1−α}≤(nτ/2)^{1−α}`; `τ^{α−1}(nτ/2)^{1−α}=(½)^{1−α}n^{1−α}`; `σ⁻²≤(4√d)²κ⁻²`.
`σ := |kj|`, affine CoV coefficient `kj`. -/
theorem echo_col_bound_regionM (hd : 0 < d) (P : LDParameters d)
    {s a c τ κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (hτ : 1 ≤ τ) (hκ : 1 ≤ κ) (hσ : κ / (4 * Real.sqrt d) ≤ σ) (hσpos : 0 < σ)
    (hσ' : σ ≤ (101 / 100) * κ)
    (hamp : 0 ≤ ratioAmp) (hratio : ratioAmp ≤ 100 / 99) (hA : (99 / 200) * κ * τ ≤ A)
    (hkj : |kj| = σ) (hn1 : 1 ≤ n) (hn' : n = |kj - ℓj|) (haP : a = P.a) :
    ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ, echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ echoColRegionMConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
          * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
  subst haP
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set β : ℝ := c * P.lamInf / (d : ℝ) with hβdef
  have hβpos : 0 < β := by rw [hβdef]; positivity
  have hs0 : 0 < s := by linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hτpos : 0 < τ := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hσne : σ ≠ 0 := hσpos.ne'
  have hnpos : 0 < n := by linarith
  have hkjne : kj ≠ 0 := by intro h; rw [h, abs_zero] at hkj; exact hσpos.ne' hkj.symm
  set α : ℝ := echoAlpha s P.a with hαdef
  have hα1 : 1 < α := by rw [hαdef]; exact one_lt_echoAlpha ha hs1 ha'
  have hαpos : 0 < α := lt_trans zero_lt_one hα1
  have h1α : 1 - α ≤ 0 := by linarith
  have hidexp : (1 + P.a - s) * α = α - 1 := by rw [hαdef]; exact echo_rpow_id_exponent hs1 ha'
  set c₂ : ℝ := (P.a * P.delta / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
      * ((2 : ℝ) * (Real.sqrt 2) ^ (P.a + 1))⁻¹ with hc₂def
  have hc₂pos : 0 < c₂ := by
    rw [hc₂def]
    have h1 : (0:ℝ) < P.a * P.delta / 4 := div_pos (mul_pos P.ha_lo P.hdelta) (by norm_num)
    have h2 : (0:ℝ) < ((99 : ℝ) / 200) ^ s := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : (0:ℝ) < ((2 : ℝ) * (Real.sqrt 2) ^ (P.a + 1))⁻¹ := by positivity
    positivity
  set Cpoly : ℝ := α ^ α * Real.exp (-α) with hCpolydef
  have hCpoly_nonneg : 0 ≤ Cpoly := by
    rw [hCpolydef]; exact mul_nonneg (Real.rpow_nonneg hαpos.le _) (Real.exp_pos _).le
  set K₀ : ℝ := (100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1)
      * σ⁻¹ * (n * τ / 2) ^ (1 - α) * Real.exp (-(β / 2) * n ^ s) with hK₀def
  have hc₂α_nn : (0 : ℝ) ≤ c₂ ^ (-α) := Real.rpow_nonneg hc₂pos.le _
  have hκα_nn : (0 : ℝ) ≤ κ ^ ((1 - s) * α) := Real.rpow_nonneg hκpos.le _
  have hτα_nn : (0 : ℝ) ≤ τ ^ (α - 1) := Real.rpow_nonneg hτpos.le _
  have hK₀_nonneg : 0 ≤ K₀ := by
    rw [hK₀def]
    have h4 : (0 : ℝ) ≤ (n * τ / 2) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
    have hσinv : (0 : ℝ) ≤ σ⁻¹ := inv_nonneg.mpr hσpos.le
    have := (Real.exp_pos (-(β / 2) * n ^ s)).le
    positivity
  have hpt : ∀ t ∈ Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
      echoColScalarG P s c τ ratioAmp kj ℓj A t
        ≤ K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
    intro t ht
    simp only [Set.mem_inter_iff, Set.mem_Icc, RegionMcol, Set.mem_setOf_eq] at ht
    obtain ⟨⟨htlo, hthi⟩, hregM⟩ := ht
    have htpos : 0 < t := by linarith
    have htmτpos : 0 < t - τ := by
      have h0 : 0 < n * τ / (2 * σ) := by positivity
      linarith
    set v : ℝ := σ * (t - τ) with hvdef
    have hvpos : 0 < v := by rw [hvdef]; exact mul_pos hσpos htmτpos
    have hregM' : n * τ < 2 * (σ * (t - τ)) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * σ)] at hregM
      have he : (t - τ) * (2 * σ) = 2 * (σ * (t - τ)) := by ring
      linarith only [hregM, he]
    have hvgt : n * τ / 2 < v := by rw [hvdef]; linarith only [hregM']
    have hJτ : jbr τ ≤ Real.sqrt 2 * τ := jbr_le_sqrt_two_mul hτ
    have hJt : jbr t ≤ 2 * Real.sqrt 2 * τ := by
      have h1 : jbr t ≤ Real.sqrt 2 * t := jbr_le_sqrt_two_mul (by linarith)
      have h2 : Real.sqrt 2 * t ≤ 2 * Real.sqrt 2 * τ := by nlinarith [hs2pos, hthi]
      linarith
    have hgapraw := lam_sub_ge_timegap_quarter P (by linarith : (1:ℝ) ≤ t) hτ0 htlo
    have hXge0 := col_echo_X_lower_bound hs0 P.ha_lo hτ hκ hσpos hσ' hA htmτpos P.ha_lo P.hdelta
      (jbr_pos τ) (jbr_pos t) hJτ hJt hgapraw
    set X : ℝ := (lam P τ - lam P t) * A ^ s with hXdef
    set Xlb : ℝ := c₂ * v * κ ^ (s - 1) * τ ^ (s - 1 - P.a) with hXlbdef
    have hXlb_eq : Xlb = (P.a * P.delta / 4) * (100 / 101) * ((99 : ℝ) / 200) ^ s
        * ((2 : ℝ) * (Real.sqrt 2) ^ (P.a + 1))⁻¹ * (σ * (t - τ)) * κ ^ (s - 1)
        * τ ^ (s - 1 - P.a) := by
      rw [hXlbdef, hc₂def, hvdef]
    have hXlbpos : 0 < Xlb := by
      rw [hXlbdef]
      exact mul_pos (mul_pos (mul_pos hc₂pos hvpos) (Real.rpow_pos_of_pos hκpos _))
        (Real.rpow_pos_of_pos hτpos _)
    have hXge : Xlb ≤ X := by rw [hXlb_eq, hXdef]; exact hXge0
    have hpoly : X ^ α * Real.exp (-X) ≤ α ^ α * Real.exp (-α) :=
      rpow_mul_exp_neg_le hαpos.le (lt_of_lt_of_le hXlbpos hXge)
    have hexpX : Real.exp (-X) ≤ Cpoly * Xlb ^ (-α) := by
      rw [hCpolydef]; exact echo_exp_neg_le_poly hXlbpos hXge hαpos.le hpoly
    have hXlbexp : Xlb ^ (-α) = c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1) := by
      rw [hXlbdef, echo_rpow_neg_expand hc₂pos hvpos hκpos hτpos, hidexp]
    have hgainEq : (lam P t - lam P τ) * A ^ s = -X := by rw [hXdef]; ring
    have hgain : Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1) := by
      rw [hgainEq]
      calc Real.exp (-X) ≤ Cpoly * Xlb ^ (-α) := hexpX
        _ = Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1) := by
            rw [hXlbexp]; ring
    have hG_nonneg : 0 ≤ Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCpoly_nonneg hc₂α_nn)
        (Real.rpow_nonneg hvpos.le _)) hκα_nn) hτα_nn
    have hsplit := exp_neg_coordBracket_rpow_le_split (β := β) (s := s)
      (a := kj - ℓj) (b := kj * t - ℓj * τ) hβpos.le hs0.le
    rw [← hn'] at hsplit
    have hsplit_nonneg : (0 : ℝ) ≤ Real.exp (-(β / 2) * n ^ s)
        * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    have hvcap : v ^ (1 - α) ≤ (n * τ / 2) ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (mul_pos hnpos hτpos) (by norm_num)) hvgt.le h1α
    have htv : t - τ = σ⁻¹ * v := by
      rw [hvdef, ← mul_assoc, inv_mul_cancel₀ hσne, one_mul]
    have hvpow : v ^ (1 - α) = v * v ^ (-α) := by
      rw [show (1 : ℝ) - α = 1 + (-α) from by ring, Real.rpow_add hvpos, Real.rpow_one]
    have hKbar_nonneg : (0 : ℝ) ≤ (100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α)
        * τ ^ (α - 1) * σ⁻¹ * Real.exp (-(β / 2) * n ^ s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by norm_num) hCpoly_nonneg) hc₂α_nn) hκα_nn) hτα_nn) (inv_nonneg.mpr hσpos.le))
        (Real.exp_pos _).le
    simp only [echoColScalarG]
    rw [← hβdef]
    calc ratioAmp * (t - τ) * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
            * Real.exp ((lam P t - lam P τ) * A ^ s)
        ≤ ratioAmp * (t - τ) * Real.exp (-β * coordBracket (kj - ℓj) (kj * t - ℓj * τ) ^ s)
            * (Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left hgain
            (mul_nonneg (mul_nonneg hamp htmτpos.le) (Real.exp_pos _).le)
      _ ≤ ratioAmp * (t - τ)
            * (Real.exp (-(β / 2) * n ^ s) * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
            * (Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsplit (mul_nonneg hamp htmτpos.le)) hG_nonneg
      _ ≤ (100 / 99) * (t - τ)
            * (Real.exp (-(β / 2) * n ^ s) * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
            * (Cpoly * c₂ ^ (-α) * v ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hratio htmτpos.le) hsplit_nonneg) hG_nonneg
      _ = ((100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1) * σ⁻¹
            * Real.exp (-(β / 2) * n ^ s)) * v ^ (1 - α)
            * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
          rw [htv, hvpow]; ring
      _ ≤ ((100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1) * σ⁻¹
            * Real.exp (-(β / 2) * n ^ s)) * (n * τ / 2) ^ (1 - α)
            * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvcap hKbar_nonneg)
            (Real.exp_pos _).le
      _ = K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by rw [hK₀def]; ring
  have hSmeas : MeasurableSet (Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ) :=
    measurableSet_Icc.inter (measurableSet_RegionMcol τ n σ)
  have hSsub : Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ ⊆ Set.Icc τ (2 * τ) := Set.inter_subset_left
  set F0 : ℝ → ℝ := fun w => Real.exp (-(β / 2) * |w| ^ s) with hF0def
  have hF0int : Integrable F0 := by
    rw [hF0def]; exact integrable_exp_neg_rpow_abs (half_pos hβpos) hs0
  have hF0even : ∀ w, F0 (-w) = F0 w := by intro w; simp only [hF0def, abs_neg]
  obtain ⟨hAffInt, hAffEq⟩ :=
    integral_comp_affine_even (b := ℓj * τ) (ℓ := kj) hkjne F0 hF0int hF0even
  have hAeq : (fun t : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
      = (fun t : ℝ => F0 (ℓj * τ - kj * t)) := by
    funext t; simp only [hF0def]
    rw [show ℓj * τ - kj * t = -(kj * t - ℓj * τ) by ring, abs_neg]
  have hAffInt' : Integrable (fun t : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s)) := by
    rw [hAeq]; exact hAffInt
  have hgcont : Continuous (fun t : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s)) := by
    have h1 : Continuous (fun t : ℝ => |kj * t - ℓj * τ|) :=
      ((continuous_const.mul continuous_id).sub continuous_const).abs
    exact (continuous_const.mul (h1.rpow_const (fun t => Or.inr hs0.le))).rexp
  have hmaj_int : IntegrableOn (fun t => K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
      (Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ) :=
    ((hgcont.integrableOn_Icc).mono_set hSsub).const_mul K₀
  have hmono : ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
        echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
          K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
    setIntegral_mono_on ((integrableOn_echoColScalarG P s c τ ratioAmp kj ℓj A).mono_set hSsub)
      hmaj_int hSmeas hpt
  have henlarge : ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
        Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s)
      ≤ ∫ t : ℝ, Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by
    have hIntUniv : IntegrableOn (fun t : ℝ => Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
        Set.univ := by rw [integrableOn_univ]; exact hAffInt'
    have hle := setIntegral_mono_set hIntUniv
      ((ae_restrict_iff' MeasurableSet.univ).mpr
        (Filter.Eventually.of_forall (fun t _ => (Real.exp_pos _).le)))
      (Filter.EventuallySubset.of_subset (Set.subset_univ (Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ)))
    rwa [setIntegral_univ] at hle
  have hEM : (∫ w : ℝ, Real.exp (-(β / 2) * |w| ^ s)) = echoConstM (β / 2) s := rfl
  have hCoVval : (∫ t : ℝ, Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s))
      = σ⁻¹ * echoConstM (β / 2) s := by
    rw [hAeq]
    have h := hAffEq; simp only [hF0def] at h
    rw [h, hkj, hEM]
  have hσinv2 : σ⁻¹ * σ⁻¹ = σ ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hσpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_two, mul_inv]
  have hDcap : τ ^ (α - 1) * (n * τ / 2) ^ (1 - α) = (1 / 2 : ℝ) ^ (1 - α) * n ^ (1 - α) :=
    echo_rpow_half_cancel hτpos hnpos
  have hn1α : n ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 h1α
  have hσ2le : σ ^ (-2 : ℝ) ≤ (4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ) :=
    sigma_inv_sq_col hd hκ hσpos hσ
  have hexpred : Real.exp (-(β / 2) * n ^ s) ≤ Real.exp (-(β / 4) * n ^ s) := by
    apply Real.exp_le_exp.mpr
    have : (β / 4) * n ^ s ≤ (β / 2) * n ^ s :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnpos.le s)
    linarith
  have hκcomb : κ ^ ((1 - s) * α) * κ ^ (-2 : ℝ) = κ ^ ((1 - s) * α - 2) := by
    rw [← Real.rpow_add hκpos]; congr 1
  have hc4 : c * P.lamInf / (4 * (d : ℝ)) = β / 4 := by rw [hβdef]; ring
  have hcore : n ^ (1 - α) * σ ^ (-2 : ℝ) * Real.exp (-(β / 2) * n ^ s)
      ≤ 1 * ((4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ)) * Real.exp (-(β / 4) * n ^ s) :=
    mul_le_mul (mul_le_mul hn1α hσ2le (Real.rpow_nonneg hσpos.le _) (by norm_num))
      hexpred (Real.exp_pos _).le (by positivity)
  have hMeq : (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * (1 / 2 : ℝ) ^ (1 - α)
      * (4 * Real.sqrt d) ^ 2 = echoColRegionMConst P s c := by
    unfold echoColRegionMConst
    rw [hCpolydef, hc₂def, hβdef, hαdef]
  rw [← hMeq, hc4]
  have hPrefix_nonneg : 0 ≤ (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s
      * κ ^ ((1 - s) * α) * (1 / 2 : ℝ) ^ (1 - α) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCpoly_nonneg)
      hc₂α_nn) (echoConstM_nonneg (β / 2) s)) hκα_nn) (Real.rpow_nonneg (by norm_num) _)
  calc ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ, echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
          K₀ * Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := hmono
    _ = K₀ * ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
          Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) := by rw [MeasureTheory.integral_const_mul]
    _ ≤ K₀ * ∫ t : ℝ, Real.exp (-(β / 2) * |kj * t - ℓj * τ| ^ s) :=
        mul_le_mul_of_nonneg_left henlarge hK₀_nonneg
    _ = K₀ * (σ⁻¹ * echoConstM (β / 2) s) := by rw [hCoVval]
    _ = ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s) * κ ^ ((1 - s) * α)
          * ((1 / 2 : ℝ) ^ (1 - α) * n ^ (1 - α)) * σ ^ (-2 : ℝ)
          * Real.exp (-(β / 2) * n ^ s) := by
        rw [hK₀def, show (100 / 99) * Cpoly * c₂ ^ (-α) * κ ^ ((1 - s) * α) * τ ^ (α - 1)
              * σ⁻¹ * (n * τ / 2) ^ (1 - α) * Real.exp (-(β / 2) * n ^ s)
              * (σ⁻¹ * echoConstM (β / 2) s)
            = ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s) * κ ^ ((1 - s) * α)
              * (τ ^ (α - 1) * (n * τ / 2) ^ (1 - α)) * (σ⁻¹ * σ⁻¹)
              * Real.exp (-(β / 2) * n ^ s) from by ring, hDcap, hσinv2]
    _ = ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * κ ^ ((1 - s) * α)
          * (1 / 2 : ℝ) ^ (1 - α))
          * (n ^ (1 - α) * σ ^ (-2 : ℝ) * Real.exp (-(β / 2) * n ^ s)) := by ring
    _ ≤ ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * κ ^ ((1 - s) * α)
          * (1 / 2 : ℝ) ^ (1 - α))
          * (1 * ((4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ)) * Real.exp (-(β / 4) * n ^ s)) :=
        mul_le_mul_of_nonneg_left hcore hPrefix_nonneg
    _ = (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * (1 / 2 : ℝ) ^ (1 - α)
          * (4 * Real.sqrt d) ^ 2 * κ ^ ((1 - s) * α - 2) * Real.exp (-(β / 4) * n ^ s) := by
        rw [show ((100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * κ ^ ((1 - s) * α)
              * (1 / 2 : ℝ) ^ (1 - α))
              * (1 * ((4 * Real.sqrt d) ^ 2 * κ ^ (-2 : ℝ)) * Real.exp (-(β / 4) * n ^ s))
            = (100 / 99) * Cpoly * c₂ ^ (-α) * echoConstM (β / 2) s * (1 / 2 : ℝ) ^ (1 - α)
              * (4 * Real.sqrt d) ^ 2 * (κ ^ ((1 - s) * α) * κ ^ (-2 : ℝ))
              * Real.exp (-(β / 4) * n ^ s) from by ring, hκcomb]

/-- **(11b deliverable) Column scalar echo bound** (transpose of `scalar_echo_bound`).
The window `[τ,2τ]` splits at the `RegionNcol`/`RegionMcol` boundary; `E0`/`N`/`M`
assemble into `C_⋆^col·κ^{(1−s)α−2}·e^{−(cλ_∞/4d)nˢ}`.  `σ := |kj|`. -/
theorem col_scalar_echo_bound (hd : 0 < d) (P : LDParameters d)
    {s a c τ κ σ kj ℓj A ratioAmp n : ℝ}
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3 * s - 1) / 2) (hc : 0 < c)
    (hτ : 1 ≤ τ) (hκ : 1 ≤ κ) (hσ : κ / (4 * Real.sqrt d) ≤ σ)
    (hσ' : σ ≤ (101 / 100) * κ) (hσpos : 0 < σ) (hamp : 0 ≤ ratioAmp)
    (hratio : ratioAmp ≤ 100 / 99) (hA : (99 / 200) * κ * τ ≤ A) (hkj : |kj| = σ)
    (hn : 0 ≤ n) (hn' : n = |kj - ℓj|) (haP : a = P.a) (hndich : n = 0 ∨ 1 ≤ n) :
    ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ ratioAmp kj ℓj A t
      ≤ echoColScalarConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
          * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
  have hs0 : 0 < s := by linarith
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκXnn : (0 : ℝ) ≤ κ ^ ((1 - s) * echoAlpha s a - 2) := Real.rpow_nonneg hκpos.le _
  have hEnn : (0 : ℝ) ≤ Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := (Real.exp_pos _).le
  have hα : 0 ≤ echoAlpha s P.a := by
    rw [← haP]; exact le_of_lt (lt_trans zero_lt_one (one_lt_echoAlpha ha hs1 ha'))
  have hE0nn : 0 ≤ echoColE0Const P s c := echoColE0Const_nonneg P s c
  have hNnn : 0 ≤ echoColRegionNConst P s c := echoColRegionNConst_nonneg P s c
  have hMnn : 0 ≤ echoColRegionMConst P s c := echoColRegionMConst_nonneg P s c hα
  rcases hndich with rfl | hn1
  · have hkjeq : kj = ℓj := sub_eq_zero.mp (abs_eq_zero.mp hn'.symm)
    have hℓj : |ℓj| = σ := by rw [← hkjeq]; exact hkj
    rw [Real.zero_rpow hs0.ne', mul_zero, Real.exp_zero, mul_one]
    calc ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ ratioAmp kj ℓj A t
        ≤ echoColE0Const P s c * κ ^ ((1 - s) * echoAlpha s a - 2) :=
          echo_col_bound_E0 hd P hs hs1 ha ha' hc hτ hκ hσ hσpos hamp hratio hA hℓj hkjeq
      _ ≤ echoColScalarConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2) := by
          refine mul_le_mul_of_nonneg_right ?_ hκXnn
          unfold echoColScalarConst; linarith
  · have hC_N :=
      echo_col_bound_regionN hd P hs hs1 ha ha' hc hτ hκ hσ hσpos hamp hratio hA hkj hn1 hn'
    have hC_M :=
      echo_col_bound_regionM hd P hs hs1 ha ha' hc hτ hκ hσ hσpos hσ' hamp hratio hA hkj hn1 hn' haP
    have hNM : RegionNcol τ n σ ∪ RegionMcol τ n σ = Set.univ := by
      ext t
      simp only [Set.mem_union, RegionNcol, RegionMcol, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rcases lt_or_ge (n * τ / (2 * σ)) (t - τ) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hunion : Set.Icc τ (2 * τ)
        = Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ ∪ Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ := by
      rw [← Set.inter_union_distrib_left, hNM, Set.inter_univ]
    have hdisj : Disjoint (Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ)
        (Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ) := by
      apply Set.disjoint_left.mpr
      intro t htN htM
      simp only [Set.mem_inter_iff, RegionNcol, RegionMcol, Set.mem_setOf_eq] at htN htM
      linarith [htN.2, htM.2]
    have hSMmeas : MeasurableSet (Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ) :=
      measurableSet_Icc.inter (measurableSet_RegionMcol τ n σ)
    have hIntN : MeasureTheory.IntegrableOn
        (fun t => echoColScalarG P s c τ ratioAmp kj ℓj A t)
        (Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ) :=
      (integrableOn_echoColScalarG P s c τ ratioAmp kj ℓj A).mono_set Set.inter_subset_left
    have hIntM : MeasureTheory.IntegrableOn
        (fun t => echoColScalarG P s c τ ratioAmp kj ℓj A t)
        (Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ) :=
      (integrableOn_echoColScalarG P s c τ ratioAmp kj ℓj A).mono_set Set.inter_subset_left
    calc ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ ratioAmp kj ℓj A t
        = ∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ ∪ Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
            echoColScalarG P s c τ ratioAmp kj ℓj A t := by rw [← hunion]
      _ = (∫ t in Set.Icc τ (2 * τ) ∩ RegionNcol τ n σ, echoColScalarG P s c τ ratioAmp kj ℓj A t)
            + ∫ t in Set.Icc τ (2 * τ) ∩ RegionMcol τ n σ,
                echoColScalarG P s c τ ratioAmp kj ℓj A t :=
          setIntegral_union hdisj hSMmeas hIntN hIntM
      _ ≤ echoColRegionNConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)
            + echoColRegionMConst P s c * κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by
          refine add_le_add (le_trans hC_N ?_) hC_M
          refine mul_le_mul_of_nonneg_right ?_ hEnn
          exact mul_le_mul_of_nonneg_left (echo_kappa_neg2_le hs1 ha ha' hκ) hNnn
      _ = (echoColRegionNConst P s c + echoColRegionMConst P s c)
            * (κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)) := by ring
      _ ≤ echoColScalarConst P s c
            * (κ ^ ((1 - s) * echoAlpha s a - 2)
              * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hκXnn hEnn)
          unfold echoColScalarConst; linarith
      _ = echoColScalarConst P s c
            * κ ^ ((1 - s) * echoAlpha s a - 2)
            * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * n ^ s) := by ring

end LandauDamping.Echo
