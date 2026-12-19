import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.FrequencyLine
import LandauDamping.Echo.ResonantCore

/-!
# The row bound (M010)

Row reductions, the per-`ℓ` majorant and `∫⁻` bridge, the diagonal and
off-resonant row contributions, the small-time branch, and the assembled
`echo_row_bound`.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

Every bracket in this module is either the **drift** bracket
`mixedBracket (k − ℓ) (kt − ℓτ)` or the **on-line gain** bracket `mixedBracket k (kt)`;
both carry the velocity-frequency argument in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)`
(the source typed it in the **sup**-normed `PDEGeometry.X d = Fin d → ℝ`).  Statements are
verbatim modulo that re-typing.  Proof-step differences:

| source | here |
|---|---|
| `sqrt_etaFreqSq_le_mixedBracket` + `rmag_modeVel` | `mul_latticeNorm_le_mixedBracket_onLine` |
| `simp only [rmag, kvec]` unfolding to `√(∑ᵢ kᵢ²)` | `CylinderFourier.latticeNorm_eq_sqrt_sum` |
| `(… : Fin d → ℝ)` ascriptions on the drift vector | `(… : EuclideanSpace ℝ (Fin d))` |

The gain bracket `mixedBracket k.val (modeVel t k)` **is** `AnalysisBase`'s on-line bracket
`mixedBracket k (t • latticeToEuclidean k)` (by `rfl`), so `SourceNormalized/FrequencyLine`'s
`B(t,k)` API applies to it directly; `mul_latticeNorm_le_mixedBracket_onLine` is the one place
the row estimate actually needs it (the amplitude/threshold hypothesis `|k|·t ≤ A` of
`scalar_echo_bound`).

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/Row.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing above;
proofs verbatim except where the norm instance discharges a coordinate computation.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Row reductions + per-`ℓ` majorant + `∫⁻` bridge + measurable window split (M010.a)

Binding scaffolding shared by the diagonal/off-resonant row bound (M010.b) and the
resonant-core row bound (M010.c).  Nothing here is a region estimate: it turns the
concrete kernel `Sch` into the abstract analytic shape the region lemmas consume.

* **(R0b)** `jbr_ratio_le_two_pow` — the `⟨t⟩^b/⟨τ⟩^b` time-weight ratio is `≤ 2^b`
  on the resonant window (`⟨t⟩ ≤ 2⟨τ⟩` since `1+t² ≤ 4(1+τ²)` for `τ ≥ t/2 ≥ 0`).
* **(R0c)** `amp_le_ratio` — the amplitude `|⟨k,ℓ⟩|/‖ℓ‖²` is `≤ ‖k‖/‖ℓ‖` (discrete
  Cauchy–Schwarz; `‖ℓ‖ > 0` because `ℓ ≠ 0` is built into `Lat d`).
* **(λ-reduction)** `exp_neg_lam_le_lamInf` — replacing the time-dependent rate
  `λ(τ)` by the floor `λ_∞` weakens the decay (`λ_∞ < λ(τ)`), fixing the abstract
  rate `β = c·λ_∞`.
* **(Majorant)** `rowMajorant` / `Sch_le_row_majorant` — the per-`ℓ` pointwise
  bound assembling R0b·R0c·λ-reduction; the gain factor is *kept* (the resonant
  core needs it, so it is not dropped here).
* **(∫⁻ bridge)** `kernelE_setLIntegral_le_ofReal` — the `ℝ≥0∞ ↔ ℝ` seam:
  `∫⁻ ofReal(Sch) ≤ ofReal(∫ majorant)` via pointwise `ofReal` monotonicity and
  `ofReal_integral_eq_lintegral_ofReal` on the (continuous, hence integrable)
  majorant.
* **(Window split)** `row_window_split` — `[t/2,t] = ([t/2,t] ∩ Res) ∪ ([t/2,t] ∩ RegionO)`,
  the disjoint measurable partition at the resonance threshold.
-/

/-- The `ℝ≥0∞` kernel of `Sch` is just `ENNReal.ofReal` of `Sch` (definitional). -/
theorem kernelE_Sch (P : LDParameters d) (s c t τ : ℝ) (k ℓ : Lat d) :
    kernelE (Sch P s c) t τ k ℓ = ENNReal.ofReal (Sch P s c t τ k ℓ) := rfl

/-- Off the support `τ ≤ t` (i.e. for `t < τ`) the `ℝ≥0∞` kernel vanishes:
`Sch` is `0` on the `else` branch, so `kernelE (Sch …) = ofReal 0 = 0`. -/
theorem kernelE_Sch_eq_zero_of_lt (P : LDParameters d) (s c t τ : ℝ) (k ℓ : Lat d)
    (h : t < τ) : kernelE (Sch P s c) t τ k ℓ = 0 := by
  rw [kernelE_Sch]
  unfold Sch
  rw [if_neg (not_le.mpr h)]
  exact ENNReal.ofReal_zero

/-- **(M002 row window-additivity bridge.)**  For `t ≥ 0`, the full Schur **row**
mass `SchurTest.rowSum (Sch P s c) t k` (integrating `τ` over `Set.Ici 0`) splits
as the non-resonant window `[0, t/2]` plus the resonant window `[t/2, t]`.  The
tail `(t, ∞)` contributes nothing since `Sch` vanishes there
(`kernelE_Sch_eq_zero_of_lt`); the overlap `{t/2}` is `volume`-null. -/
theorem rowSum_Sch_eq (P : LDParameters d) (s c : ℝ) {t : ℝ} (ht : 0 ≤ t) (k : Lat d) :
    SchurTest.rowSum (Sch P s c) t k
      = nonResRowSum P s c t k + echoRowSum P s c t k := by
  unfold SchurTest.rowSum nonResRowSum echoRowSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro ℓ
  have ht2 : (0 : ℝ) ≤ t / 2 := by linarith
  have ht2t : t / 2 ≤ t := by linarith
  -- `Ici 0 = Icc 0 (t/2) ∪ Ioi (t/2)`, disjointly.
  rw [(Set.Icc_union_Ioi_eq_Ici ht2).symm,
    lintegral_union measurableSet_Ioi
      (by rw [Set.disjoint_left]; rintro x ⟨_, hx2⟩ hx3; exact absurd hx3 (not_lt.mpr hx2))]
  congr 1
  -- `∫⁻_{(t/2,∞)} = ∫⁻_{[t/2,t]}` : split off the null tail `(t,∞)` and correct `Ioc ↦ Icc`.
  rw [(Set.Ioc_union_Ioi_eq_Ioi ht2t).symm,
    lintegral_union measurableSet_Ioi
      (by rw [Set.disjoint_left]; rintro x ⟨_, hx2⟩ hx3; exact absurd hx3 (not_lt.mpr hx2)),
    setLIntegral_eq_zero measurableSet_Ioi
      (fun τ hτ => kernelE_Sch_eq_zero_of_lt P s c t τ k ℓ hτ),
    add_zero]
  exact setLIntegral_congr Ioc_ae_eq_Icc

/-- **(M002 column window-additivity bridge.)**  For `τ ≥ 0`, the full Schur
**column** mass `SchurTest.colSum (Sch P s c) τ ℓ` (integrating `t` over
`Set.Ici 0`) splits as the resonant window `[τ, 2τ]` plus the non-resonant window
`[2τ, ∞)`.  The head `[0, τ)` contributes nothing since `Sch` vanishes for `t < τ`
(`kernelE_Sch_eq_zero_of_lt`); the overlap `{2τ}` is `volume`-null. -/
theorem colSum_Sch_eq (P : LDParameters d) (s c : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (ℓ : Lat d) :
    SchurTest.colSum (Sch P s c) τ ℓ
      = resColSum P s c τ ℓ + echoColSum P s c τ ℓ := by
  unfold SchurTest.colSum resColSum echoColSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro k
  have hτ2 : τ ≤ 2 * τ := by linarith
  -- `Ici 0 = Ico 0 τ ∪ Ici τ`; the head `[0,τ)` is off-support, hence null.
  rw [(Set.Ico_union_Ici_eq_Ici hτ).symm,
    lintegral_union measurableSet_Ici
      (by rw [Set.disjoint_left]; rintro x ⟨_, hx2⟩ hx3; exact absurd hx3 (not_le.mpr hx2)),
    setLIntegral_eq_zero measurableSet_Ico
      (fun t ht => kernelE_Sch_eq_zero_of_lt P s c t τ k ℓ ht.2),
    zero_add]
  -- `Ici τ = Icc τ (2τ) ∪ Ioi (2τ)`, then correct `Ioi (2τ) ↦ Ici (2τ)` (null point `{2τ}`).
  rw [(Set.Icc_union_Ioi_eq_Ici hτ2).symm,
    lintegral_union measurableSet_Ioi
      (by rw [Set.disjoint_left]; rintro x ⟨_, hx2⟩ hx3; exact absurd hx3 (not_lt.mpr hx2))]
  congr 1
  exact setLIntegral_congr Ioi_ae_eq_Ici

/-- **(R0b)** On the resonant window `τ ∈ [t/2, t]` (with `t ≥ 0`) the `⟨t⟩/⟨τ⟩`
time-weight ratio is `≤ 2^b`.  `⟨·⟩` is increasing on `[0,∞)` with
`⟨t⟩ ≤ 2⟨τ⟩` (because `1 + t² ≤ 4(1 + τ²)` when `τ ≥ t/2 ≥ 0`), and `b > 0`
(`P.hb : 6 < b`), so `rpow` monotonicity gives the bound. -/
theorem jbr_ratio_le_two_pow (P : LDParameters d) {t τ : ℝ} (ht : 0 ≤ t)
    (hτ : τ ∈ Set.Icc (t / 2) t) :
    jbr t ^ P.b / jbr τ ^ P.b ≤ 2 ^ P.b := by
  obtain ⟨hτlo, hτhi⟩ := hτ
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  have hjt : 0 < jbr t := jbr_pos t
  have hjτ : 0 < jbr τ := jbr_pos τ
  have hjt_eq : jbr t = Real.sqrt (1 + t ^ 2) := by
    unfold LandauDamping.jbr; rw [Real.norm_eq_abs, sq_abs]
  have hjτ_eq : jbr τ = Real.sqrt (1 + τ ^ 2) := by
    unfold LandauDamping.jbr; rw [Real.norm_eq_abs, sq_abs]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have h2mul : (2 : ℝ) * Real.sqrt (1 + τ ^ 2) = Real.sqrt (4 * (1 + τ ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  have hle : jbr t ≤ 2 * jbr τ := by
    rw [hjt_eq, hjτ_eq, h2mul]
    apply Real.sqrt_le_sqrt
    nlinarith [hτlo, ht,
      mul_nonneg (show (0 : ℝ) ≤ τ - t / 2 by linarith) (show (0 : ℝ) ≤ τ + t / 2 by linarith)]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hjτ P.b),
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hjτ.le]
  exact Real.rpow_le_rpow hjt.le hle hb0

/-- **(R0c)** The amplitude factor is comparable to the length ratio:
`amp k ℓ = |⟨k,ℓ⟩|/‖ℓ‖² ≤ ‖k‖/‖ℓ‖ = rmag (kvec k)/rmag (kvec ℓ)`.  Discrete
Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`) then division by `‖ℓ‖² > 0`
(`ℓ ≠ 0` is built into `Lat d`). -/
theorem amp_le_ratio (k ℓ : Lat d) :
    amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := by
  have hrk : rmag (kvec k) = Real.sqrt (∑ i : Fin d, (k.val i : ℝ) ^ 2) :=
    CylinderFourier.latticeNorm_eq_sqrt_sum k.val
  have hrl : rmag (kvec ℓ) = Real.sqrt (∑ i : Fin d, (ℓ.val i : ℝ) ^ 2) :=
    CylinderFourier.latticeNorm_eq_sqrt_sum ℓ.val
  have hSK0 : 0 ≤ ∑ i : Fin d, (k.val i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSL0 : 0 ≤ ∑ i : Fin d, (ℓ.val i : ℝ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSLpos : 0 < ∑ i : Fin d, (ℓ.val i : ℝ) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ℓ.property
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    have hi' : (ℓ.val i : ℝ) ≠ 0 := by exact_mod_cast hi
    positivity
  have hrlpos : 0 < rmag (kvec ℓ) := by rw [hrl]; exact Real.sqrt_pos.mpr hSLpos
  have hne : rmag (kvec ℓ) ≠ 0 := hrlpos.ne'
  have hCS : (∑ i : Fin d, (k.val i : ℝ) * (ℓ.val i : ℝ)) ^ 2
      ≤ (∑ i : Fin d, (k.val i : ℝ) ^ 2) * ∑ i : Fin d, (ℓ.val i : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (k.val i : ℝ)) (fun i => (ℓ.val i : ℝ))
  have hPabs : |∑ i : Fin d, (k.val i : ℝ) * (ℓ.val i : ℝ)| ≤ rmag (kvec k) * rmag (kvec ℓ) := by
    rw [hrk, hrl, ← Real.sqrt_mul hSK0, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hCS
  have hSLeq : (∑ i : Fin d, (ℓ.val i : ℝ) ^ 2) = rmag (kvec ℓ) * rmag (kvec ℓ) := by
    rw [hrl, Real.mul_self_sqrt hSL0]
  have halg : (rmag (kvec k) / rmag (kvec ℓ)) * (rmag (kvec ℓ) * rmag (kvec ℓ))
      = rmag (kvec k) * rmag (kvec ℓ) := by
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_assoc, div_self hne, mul_one]
  unfold amp
  rw [div_le_iff₀ hSLpos, hSLeq, halg]
  exact hPabs

/-- **(λ-reduction)** Lowering the time-dependent Gevrey rate `λ(τ)` to the floor
`λ_∞` weakens the decay: for `c > 0` and `B ≥ 0`,
`exp(-(c·λ(τ))·B) ≤ exp(-(c·λ_∞)·B)`.  This fixes the abstract decay rate at
`β = c·λ_∞` (`GevreyRadius.lamInf_lt_lam`). -/
theorem exp_neg_lam_le_lamInf (P : LDParameters d) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (τ : ℝ) :
    Real.exp (-(c * lam P τ) * B) ≤ Real.exp (-(c * P.lamInf) * B) := by
  apply Real.exp_le_exp.mpr
  have h : P.lamInf ≤ lam P τ := (lamInf_lt_lam P τ).le
  nlinarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr h)) hB]

/-- The per-`ℓ` **row majorant** of the concrete kernel on the resonant window:
`2^b · (‖k‖/‖ℓ‖) · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ) · gain`, with the gain
`gain = exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ)` **kept** (the resonant core M010.c consumes it).
It is `≥ Sch` on `[t/2,t]` (`Sch_le_row_majorant`) and integrable in `τ`
(continuous). -/
noncomputable def rowMajorant (P : LDParameters d) (s c t : ℝ) (k ℓ : Lat d) (τ : ℝ) : ℝ :=
  2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
    * Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
    * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)

/-- The row majorant is nonnegative on the resonant window (there `t − τ ≥ 0`). -/
theorem rowMajorant_nonneg (P : LDParameters d) {s c t τ : ℝ} (ht : 0 ≤ t)
    (hτ : τ ∈ Set.Icc (t / 2) t) (k ℓ : Lat d) :
    0 ≤ rowMajorant P s c t k ℓ τ := by
  obtain ⟨_, hτhi⟩ := hτ
  unfold rowMajorant
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · exact Real.rpow_nonneg (by norm_num) _
  · exact div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  · linarith
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

/-- The row majorant is continuous in `τ` (each factor is): input to `IntegrableOn`. -/
theorem continuous_rowMajorant (P : LDParameters d) (s c t : ℝ) (k ℓ : Lat d) :
    Continuous (fun τ : ℝ => rowMajorant P s c t k ℓ τ) := by
  unfold rowMajorant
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
  have hexp2 : Continuous (fun τ : ℝ =>
      Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)) :=
    ((continuous_const.sub (continuous_lam P)).mul continuous_const).rexp
  exact ((continuous_const.mul (continuous_const.sub continuous_id)).mul hexp1).mul hexp2

/-- **(Majorant)** The concrete kernel is dominated by `rowMajorant` on the
resonant window `τ ∈ [t/2, t]`: assemble R0b (`jbr_ratio_le_two_pow`),
R0c (`amp_le_ratio`) and the λ-reduction (`exp_neg_lam_le_lamInf`), keeping the
common gain factor.  All five factors are nonnegative, so the product is
monotone. -/
theorem Sch_le_row_majorant (P : LDParameters d) {s c t τ : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) (hτ : τ ∈ Set.Icc (t / 2) t) (k ℓ : Lat d) :
    Sch P s c t τ k ℓ ≤ rowMajorant P s c t k ℓ τ := by
  have hτt : τ ≤ t := hτ.2
  have htau : (0 : ℝ) ≤ t - τ := by linarith
  unfold Sch rowMajorant
  rw [if_pos hτt]
  set MB := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  set MB2 := mixedBracket k.val (modeVel t k) with hMB2
  have hMBnn : 0 ≤ MB ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
  have h1 : jbr t ^ P.b / jbr τ ^ P.b ≤ 2 ^ P.b := jbr_ratio_le_two_pow P ht hτ
  have h2 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
  have h4 : Real.exp (-(c * lam P τ) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    exp_neg_lam_le_lamInf P hc hMBnn τ
  have h1nn : 0 ≤ jbr t ^ P.b / jbr τ ^ P.b :=
    div_nonneg (Real.rpow_nonneg (jbr_pos t).le _) (Real.rpow_nonneg (jbr_pos τ).le _)
  have h2nn : 0 ≤ amp k ℓ := by
    unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hg1nn : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
  have hg2nn : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  have c1 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) := mul_le_mul h1 h2 h2nn hg1nn
  have c2 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ) :=
    mul_le_mul_of_nonneg_right c1 htau
  have c3 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ) * Real.exp (-(c * P.lamInf) * MB ^ s) :=
    mul_le_mul c2 h4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg hg1nn hg2nn) htau)
  exact mul_le_mul_of_nonneg_right c3 (Real.exp_pos _).le

/-- **(∫⁻ bridge)** The `ℝ≥0∞ ↔ ℝ` seam: the resonant-window `lintegral` of the
concrete kernel is bounded by `ofReal` of the ordinary integral of the row
majorant.  Route: pointwise `ofReal` monotonicity of `Sch ≤ rowMajorant`
(`Sch_le_row_majorant`), then `ofReal_integral_eq_lintegral_ofReal` on the
majorant, which is nonnegative and integrable (continuous) on the compact window. -/
theorem kernelE_setLIntegral_le_ofReal (P : LDParameters d) {s c t : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) (k ℓ : Lat d) :
    ∫⁻ τ in Set.Icc (t / 2) t, kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t, rowMajorant P s c t k ℓ τ) := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (t / 2) t)] (fun τ => rowMajorant P s c t k ℓ τ) :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun τ hτ => rowMajorant_nonneg P ht hτ k ℓ)
  have hint : IntegrableOn (fun τ => rowMajorant P s c t k ℓ τ) (Set.Icc (t / 2) t) :=
    (continuous_rowMajorant P s c t k ℓ).integrableOn_Icc
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun τ hτ => ?_)
  rw [kernelE_Sch]
  exact ENNReal.ofReal_le_ofReal (Sch_le_row_majorant P hc ht hτ k ℓ)

/-- **(Window split)** The resonant window is the disjoint measurable union of its
resonant core and off-resonant part: `Res`/`RegionO` are complementary at the
resonance threshold, so `setIntegral_union` applies per `ℓ` (M010.b/M010.c). -/
theorem row_window_split (t : ℝ) (k ℓ : Lat d) :
    Set.Icc (t / 2) t
      = (Set.Icc (t / 2) t ∩ Res t k ℓ) ∪ (Set.Icc (t / 2) t ∩ RegionO t k ℓ) := by
  rw [← Set.inter_union_distrib_left]
  have hcover : Res t k ℓ ∪ RegionO t k ℓ = Set.univ := by
    ext τ
    simp only [Res, RegionO, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact lt_or_ge _ _
  rw [hcover, Set.inter_univ]

/-! ### Diagonal + off-resonant row contributions (M010.b)

Consuming the M010.a scaffolding (`rowMajorant`, the `∫⁻` bridge, the window
split) together with the M009 region estimates, this section bounds the two
"easy" pieces of `echoRowSum` for `t ≥ 1`, `k ≠ 0`:

* the **diagonal** `ℓ = k` full-window contribution (`m = k − k = 0`, amplitude
  ratio `1`), via `echo_bound_regionD`, giving `2^b · echoConstD (c·λ_∞) s`;
* the **off-resonant** per-`ℓ` contribution over `[t/2,t] ∩ RegionO`, via
  `echo_bound_regionO_permode` and the `ℤ^d`-tail assembly `echo_regionO_tsum`
  (reindex `ℓ ↦ m = k − ℓ`, enlarge to all `m`), giving
  `2^b · (C_O/8) · echoLatConstD (c·λ_∞/2) s`.

The combined deliverable `echo_row_DO_le` packages both (with `C_O` supplied by
`exists_regionO_sup_bound` at rate `c·λ_∞/2`).  The two building-block lemmas are
exposed separately for the M010.d assembly. -/

/-- For a nonzero lattice mode `k` (built into `Lat d`), the Euclidean length
`|k| = rmag (kvec k)` is at least `1`: some coordinate is a nonzero integer, so
its square is `≥ 1`, hence the sum of squares and its square root are `≥ 1`. -/
theorem one_le_rmag_kvec (k : Lat d) : 1 ≤ rmag (kvec k) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp k.property
  simp only [Pi.zero_apply] at hi
  have hz : (1 : ℤ) ≤ (k.val i) ^ 2 := by
    have hcase : k.val i ≤ -1 ∨ 1 ≤ k.val i := by omega
    rcases hcase with h | h <;> nlinarith
  have hz' : (1 : ℝ) ≤ (k.val i : ℝ) ^ 2 := by exact_mod_cast hz
  have hSK1 : (1 : ℝ) ≤ ∑ j : Fin d, (k.val j : ℝ) ^ 2 := by
    calc (1 : ℝ) ≤ (k.val i : ℝ) ^ 2 := hz'
      _ = ∑ j ∈ ({i} : Finset (Fin d)), (k.val j : ℝ) ^ 2 := by rw [Finset.sum_singleton]
      _ ≤ ∑ j : Fin d, (k.val j : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)
  have hbody : rmag (kvec k) = Real.sqrt (∑ j : Fin d, (k.val j : ℝ) ^ 2) :=
    CylinderFourier.latticeNorm_eq_sqrt_sum k.val
  rw [hbody, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt hSK1

/-- **`Cw_col(β)` — the `ℓ`-uniform column weighted lattice tail constant (M005.a).**
`Sw_s(β) + S_s(β)`, i.e. `latMagWeightedTail β s + echoLatConstD β s`.  This is the
`ℓ`-independent constant both column branches (small-`τ` M005.c, large-`τ` M005.d)
sum against, obtained from the `ℓ`-dependent shifted tail after dividing by the
transposed amplitude's `1/|ℓ|` prefactor. -/
noncomputable def colWeightedTailConst (β s : ℝ) : ℝ :=
  latMagWeightedTail (d := d) β s + echoLatConstD (d := d) β s

theorem colWeightedTailConst_nonneg (β s : ℝ) :
    0 ≤ colWeightedTailConst (d := d) β s :=
  add_nonneg (latMagWeightedTail_nonneg _ _) (echoLatConstD_nonneg _ _)

/-- **`ℓ`-uniform column weighted tail bound (M005.a).**  Dividing the `ℓ`-dependent
shifted weighted tail majorant `Sw_s(β) + |ℓ|·S_s(β)` (`weighted_latMag_shift_tsum_le`)
by the transposed amplitude's `1/|ℓ|` prefactor gives
`Sw_s(β)/|ℓ| + S_s(β) ≤ Sw_s(β) + S_s(β)`, **independent of `ℓ`**.  The uniformity
comes from the amplitude's `1/|ℓ|` prefactor (`one_le_rmag_kvec ℓ : 1 ≤ |ℓ|`), not
from any (false) uniform bound on the bare `|k|` weight — this discharges the M005
`ℓ`-uniformity firewall (see the M003 scope note). -/
theorem colWeightedTail_le {β s : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hs1 : s ≤ 1) (ℓ : Lat d) :
    (1 / rmag (kvec ℓ)) *
        (∑' k : Lat d, rmag (kvec k) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s))
      ≤ colWeightedTailConst (d := d) β s := by
  have hL1 : (1 : ℝ) ≤ rmag (kvec ℓ) := one_le_rmag_kvec ℓ
  have hLpos : 0 < rmag (kvec ℓ) := lt_of_lt_of_le one_pos hL1
  have hLne : rmag (kvec ℓ) ≠ 0 := hLpos.ne'
  have hLeq : rmag (kvec ℓ) = latMag ℓ.val := rmag_kvec_eq_latMag ℓ
  have hT := weighted_latMag_shift_tsum_le hβ hs hs1 ℓ
  have hinv_nn : 0 ≤ 1 / rmag (kvec ℓ) := by positivity
  have hSwnn : 0 ≤ latMagWeightedTail (d := d) β s := latMagWeightedTail_nonneg _ _
  calc (1 / rmag (kvec ℓ)) *
          (∑' k : Lat d, rmag (kvec k) * Real.exp (-β * latMag (k.val - ℓ.val) ^ s))
      ≤ (1 / rmag (kvec ℓ)) *
          (latMagWeightedTail (d := d) β s + latMag ℓ.val * echoLatConstD (d := d) β s) :=
        mul_le_mul_of_nonneg_left hT hinv_nn
    _ = latMagWeightedTail (d := d) β s / rmag (kvec ℓ) + echoLatConstD (d := d) β s := by
        rw [← hLeq]; field_simp
    _ ≤ colWeightedTailConst (d := d) β s := by
        unfold colWeightedTailConst
        have h := div_le_self hSwnn hL1
        linarith

/-- **(∫⁻ bridge, subset form)** For any measurable `S ⊆ [t/2, t]`, the
resonant-window `lintegral` of the concrete kernel restricted to `S` is bounded
by `ofReal` of the ordinary `S`-integral of the row majorant.  Same route as
`kernelE_setLIntegral_le_ofReal`, on the sub-window used by the off-resonant
branch. -/
theorem kernelE_setLIntegral_le_ofReal_of_subset (P : LDParameters d) {s c t : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) (k ℓ : Lat d) {S : Set ℝ} (hSmeas : MeasurableSet S)
    (hSsub : S ⊆ Set.Icc (t / 2) t) :
    ∫⁻ τ in S, kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal (∫ τ in S, rowMajorant P s c t k ℓ τ) := by
  have hnn : 0 ≤ᵐ[volume.restrict S] (fun τ => rowMajorant P s c t k ℓ τ) :=
    (ae_restrict_iff' hSmeas).mpr
      (ae_of_all _ fun τ hτ => rowMajorant_nonneg P ht (hSsub hτ) k ℓ)
  have hint : IntegrableOn (fun τ => rowMajorant P s c t k ℓ τ) S :=
    ((continuous_rowMajorant P s c t k ℓ).integrableOn_Icc).mono_set hSsub
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' hSmeas).mpr (ae_of_all _ fun τ hτ => ?_)
  rw [kernelE_Sch]
  exact ENNReal.ofReal_le_ofReal (Sch_le_row_majorant P hc ht (hSsub hτ) k ℓ)

/-- **(Diagonal `ℓ = k` row contribution.)**  For `t ≥ 1` the full resonant-window
mass of the diagonal kernel is bounded by `2^b · echoConstD (c·λ_∞) s`.  Route:
the `∫⁻` bridge to the majorant, then pointwise the majorant collapses (amplitude
ratio `rmag (kvec k)/rmag (kvec k) = 1`, difference mode `k − k = 0`, gain `≤ 1`)
to `2^b·(t−τ)·e^{−(c·λ_∞)⟨0,·⟩ˢ}`, and `echo_bound_regionD` closes the integral. -/
theorem echo_row_diag_le (P : LDParameters d) {s c t : ℝ} (hc : 0 < c) (hs : 0 < s)
    (ht : 1 ≤ t) (k : Lat d) :
    ∫⁻ τ in Set.Icc (t / 2) t, kernelE (Sch P s c) t τ k k
      ≤ ENNReal.ofReal (2 ^ P.b * echoConstD (c * P.lamInf) s) := by
  have hβ : 0 < c * P.lamInf := mul_pos hc (lt_trans P.hlam2 P.hlam2inf)
  have ht0 : 0 ≤ t := by linarith
  have hWcont : Continuous (fun τ : ℝ => (modeVel t k - modeVel τ k : EuclideanSpace ℝ (Fin d))) :=
    continuous_const.sub (continuous_modeVel k)
  have hgcont : Continuous (fun τ : ℝ => (t - τ)
      * Real.exp (-(c * P.lamInf)
          * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s)) :=
    (continuous_const.sub continuous_id).mul
      ((continuous_const.mul
        (((continuous_mixedBracket_snd (0 : LatticeVec d)).comp hWcont).rpow_const
          (fun τ => Or.inl (mixedBracket_pos _ _).ne'))).rexp)
  have hpt : ∀ τ ∈ Set.Icc (t / 2) t, rowMajorant P s c t k k τ
      ≤ 2 ^ P.b * ((t - τ)
          * Real.exp (-(c * P.lamInf)
              * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s)) := by
    intro τ hτ
    obtain ⟨hτlo, hτhi⟩ := hτ
    have hτ0 : 0 ≤ τ := by linarith
    have hrmag_pos : 0 < rmag (kvec k) := lt_of_lt_of_le one_pos (one_le_rmag_kvec k)
    have hgain : Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) ≤ 1 :=
      gain_le_one P s t τ (mixedBracket k.val (modeVel t k)) ht hτ0 hτhi (mixedBracket_nonneg _ _)
    have hbase_nn : 0 ≤ 2 ^ P.b * 1 * (t - τ)
        * Real.exp (-(c * P.lamInf)
            * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num))
        (by linarith)) (Real.exp_pos _).le
    unfold rowMajorant
    rw [sub_self k.val, div_self hrmag_pos.ne']
    refine le_trans (mul_le_of_le_one_right hbase_nn hgain) (le_of_eq ?_)
    ring
  calc ∫⁻ τ in Set.Icc (t / 2) t, kernelE (Sch P s c) t τ k k
      ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t, rowMajorant P s c t k k τ) :=
        kernelE_setLIntegral_le_ofReal P hc ht0 k k
    _ ≤ ENNReal.ofReal (2 ^ P.b * echoConstD (c * P.lamInf) s) := by
        apply ENNReal.ofReal_le_ofReal
        calc ∫ τ in Set.Icc (t / 2) t, rowMajorant P s c t k k τ
            ≤ ∫ τ in Set.Icc (t / 2) t, 2 ^ P.b * ((t - τ)
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s)) := by
              apply setIntegral_mono_on
              · exact (continuous_rowMajorant P s c t k k).integrableOn_Icc
              · exact (continuous_const.mul hgcont).integrableOn_Icc
              · exact measurableSet_Icc
              · exact hpt
          _ = 2 ^ P.b * ∫ τ in Set.Icc (t / 2) t, (t - τ)
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (0 : LatticeVec d) (modeVel t k - modeVel τ k) ^ s) :=
              integral_const_mul _ _
          _ ≤ 2 ^ P.b * echoConstD (c * P.lamInf) s :=
              mul_le_mul_of_nonneg_left (echo_bound_regionD hβ hs ht0 k (one_le_rmag_kvec k))
                (Real.rpow_nonneg (by norm_num) _)

/-- **(Off-resonant row contribution.)**  For `t ≥ 1`, summing over `ℓ` the
off-resonant part `[t/2,t] ∩ RegionO` of each per-`ℓ` kernel mass is bounded by
`2^b · (C/8) · echoLatConstD (c·λ_∞/2) s`, where `C` is any Region-O sup constant
at rate `c·λ_∞/2`.  Route: the subset `∫⁻` bridge, drop the gain, apply
`echo_bound_regionO_permode` per `ℓ`, then reindex `ℓ ↦ k − ℓ` (injective) and
enlarge to the full lattice tail `echo_regionO_tsum`. -/
theorem echo_row_regionO_le (P : LDParameters d) {s c t : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) (ht : 1 ≤ t) {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ y : ℝ, 1 ≤ y → y ^ 2 * Real.exp (-(c * P.lamInf / 2) * (y / 100) ^ s) ≤ C)
    (k : Lat d) :
    (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (2 ^ P.b * (C / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
  have hβ : 0 < c * P.lamInf := mul_pos hc (lt_trans P.hlam2 P.hlam2inf)
  have ht0 : 0 ≤ t := by linarith
  have h2b : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
  set A : ℝ := 2 ^ P.b * (C / 8) with hA
  have hAnn : 0 ≤ A := by rw [hA]; positivity
  -- injective reindexing `ℓ ↦ k − ℓ`
  have hinj : Function.Injective (fun ℓ : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h2 : k.val i - a.val i = k.val i - b.val i := by
      have := congrFun hab i
      simpa only [Pi.sub_apply] using this
    omega
  -- per-`ℓ` off-resonant bound
  have hperℓ : ∀ ℓ : Lat d,
      ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (A * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
    intro ℓ
    have hSmeas : MeasurableSet (Set.Icc (t / 2) t ∩ RegionO t k ℓ) :=
      measurableSet_Icc.inter (measurableSet_RegionO t k ℓ)
    have hSsub : Set.Icc (t / 2) t ∩ RegionO t k ℓ ⊆ Set.Icc (t / 2) t := Set.inter_subset_left
    have hWcont : Continuous
        (fun τ : ℝ => (modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))) :=
      continuous_const.sub (continuous_modeVel ℓ)
    have hpermcont : Continuous (fun τ : ℝ => (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        ((continuous_const.mul (((continuous_mixedBracket_snd (k.val - ℓ.val)).comp
          hWcont).rpow_const (fun τ => Or.inl (mixedBracket_pos _ _).ne'))).rexp))
    have hpt : ∀ τ ∈ Set.Icc (t / 2) t ∩ RegionO t k ℓ, rowMajorant P s c t k ℓ τ
        ≤ 2 ^ P.b * ((rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
            * Real.exp (-(c * P.lamInf)
                * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) := by
      intro τ hτ
      obtain ⟨hτlo, hτhi⟩ := hSsub hτ
      have hτ0 : 0 ≤ τ := by linarith
      have hgain : Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) ≤ 1 :=
        gain_le_one P s t τ (mixedBracket k.val (modeVel t k)) ht hτ0 hτhi (mixedBracket_nonneg _ _)
      have hbase_nn : 0 ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
          * Real.exp (-(c * P.lamInf)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (div_nonneg (rmag_nonneg _) (rmag_nonneg _))) (by linarith)) (Real.exp_pos _).le
      unfold rowMajorant
      refine le_trans (mul_le_of_le_one_right hbase_nn hgain) (le_of_eq ?_)
      ring
    calc ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, rowMajorant P s c t k ℓ τ) :=
          kernelE_setLIntegral_le_ofReal_of_subset P hc ht0 k ℓ hSmeas hSsub
      _ ≤ ENNReal.ofReal (A * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, rowMajorant P s c t k ℓ τ
              ≤ ∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, 2 ^ P.b
                  * ((rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                    * Real.exp (-(c * P.lamInf)
                        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) := by
                apply setIntegral_mono_on
                · exact ((continuous_rowMajorant P s c t k ℓ).integrableOn_Icc).mono_set hSsub
                · exact ((continuous_const.mul hpermcont).integrableOn_Icc).mono_set hSsub
                · exact hSmeas
                · exact hpt
            _ = 2 ^ P.b * ∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ,
                  (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                    * Real.exp (-(c * P.lamInf)
                        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
                integral_const_mul _ _
            _ ≤ 2 ^ P.b * ((C / 8)
                  * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
                mul_le_mul_of_nonneg_left
                  (echo_bound_regionO_permode (β := c * P.lamInf) hβ hs ht hC k ℓ
                    (one_le_rmag_kvec k) (one_le_rmag_kvec ℓ) hSmeas hSsub
                    (fun τ hτ => hτ.2)) h2b
            _ = A * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
                rw [hA]; ring
  calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ∑' ℓ : Lat d,
          ENNReal.ofReal (A * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
        ENNReal.tsum_le_tsum hperℓ
    _ ≤ ∑' m : LatticeVec d,
          ENNReal.ofReal (A * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun m => ENNReal.ofReal (A * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)))
    _ = ENNReal.ofReal (A * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
        echo_regionO_tsum hβ hs hs1 hAnn

/-- **(M010.b deliverable.)**  The combined diagonal + off-resonant row
contribution.  For `t ≥ 1`, `k ≠ 0`, the full-window diagonal mass together with
the off-resonant per-`ℓ` masses over `[t/2,t] ∩ RegionO` is bounded by
`2^b · echoConstD (c·λ_∞) s + 2^b · (C_O/8) · echoLatConstD (c·λ_∞/2) s`, with
`C_O` the Region-O sup constant at rate `c·λ_∞/2` (`exists_regionO_sup_bound`). -/
theorem echo_row_DO_le (P : LDParameters d) {s c t : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) (ht : 1 ≤ t) (k : Lat d) :
    ∃ C_O : ℝ, 0 ≤ C_O ∧
      (∫⁻ τ in Set.Icc (t / 2) t, kernelE (Sch P s c) t τ k k)
          + (∑' ℓ : Lat d,
              ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ENNReal.ofReal (2 ^ P.b * echoConstD (c * P.lamInf) s
            + 2 ^ P.b * (C_O / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
  have hβ : 0 < c * P.lamInf := mul_pos hc (lt_trans P.hlam2 P.hlam2inf)
  obtain ⟨C_O, hC_Onn, hC_O⟩ :=
    exists_regionO_sup_bound (γ := c * P.lamInf / 2) (s := s) (by linarith) hs
  refine ⟨C_O, hC_Onn, ?_⟩
  have hdiag := echo_row_diag_le P hc hs ht k
  have hregO := echo_row_regionO_le P hc hs hs1 ht hC_Onn hC_O k
  calc (∫⁻ τ in Set.Icc (t / 2) t, kernelE (Sch P s c) t τ k k)
          + (∑' ℓ : Lat d,
              ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (2 ^ P.b * echoConstD (c * P.lamInf) s)
          + ENNReal.ofReal (2 ^ P.b * (C_O / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
        add_le_add hdiag hregO
    _ = ENNReal.ofReal (2 ^ P.b * echoConstD (c * P.lamInf) s
          + 2 ^ P.b * (C_O / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
        rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (echoConstD_nonneg _ _))
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity))
              (echoLatConstD_nonneg _ _))]

/-- **(Resonant-core row contribution, M010.c.)**  For `t ≥ 1`, the sum over `ℓ`
of the resonant-window slice `[t/2,t] ∩ Res` of each per-`ℓ` kernel mass is bounded
by `2^b · C_⋆ · d · (S1_s(c''))^d`, `c'' = c·λ_∞/(4d)`, `C_⋆ = echoScalarConst`.
Route: the subset `∫⁻` bridge to `rowMajorant`, enlarge `Res → [t/2,t]`, select the
active coordinate `j⋆` (`exists_coord_ge_of_resonant`), coordinate-split the decay
(`exp_neg_mixedBracket_rpow_le_prod`), drop the `τ`-independent spectator product
(`coordBracket ≥ |·|`), match the active factor to `echoScalarG`, apply the
mode-uniform `scalar_echo_bound`, then reindex `ℓ ↦ (j, k − ℓ)` into `∑_j ∑'_m` and
apply `echo_core_bound`. -/
theorem echo_row_core_le (P : LDParameters d) {s c t : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) (ht : 1 ≤ t) (k : Lat d) :
    (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c * (d : ℝ)
          * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hs0 : 0 < s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hβpos : 0 < c * P.lamInf := mul_pos hc hlamInf
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrtd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hκpos_rmag : 0 < rmag (kvec k) := lt_of_lt_of_le one_pos (one_le_rmag_kvec k)
  have hα : 0 ≤ echoAlpha s P.a :=
    le_of_lt (lt_trans zero_lt_one (one_lt_echoAlpha P.ha_lo hs1 ha'))
  -- injective reindex `ℓ ↦ k − ℓ`
  have hinj : Function.Injective (fun ℓ : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h2 : k.val i - a.val i = k.val i - b.val i := by
      have := congrFun hab i; simpa only [Pi.sub_apply] using this
    omega
  -- per-ℓ bound
  have hperℓ : ∀ ℓ : Lat d,
      (∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ∑ j : Fin d, ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
            * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))) := by
    intro ℓ
    by_cases hres : ∃ τ ∈ Set.Icc (t / 2) t,
        rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t
    · -- resonant slice
      obtain ⟨jstar, hjstar⟩ := exists_coord_ge_of_resonant hd t (by linarith) k ℓ hres
      obtain ⟨hlow, hhigh⟩ := amplitude_comparability t (by linarith) k ℓ hres
      have hkres : rmag (kvec k) ≤ (100 / 99) * rmag (kvec ℓ) :=
        k_le_of_resonant t (by linarith) k ℓ hres
      have hℓpos : 0 < rmag (kvec ℓ) := by linarith [hlow, one_le_rmag_kvec k]
      have hcoordle : |(ℓ.val jstar : ℝ)| ≤ rmag (kvec ℓ) := by
        rw [show rmag (kvec ℓ) = Real.sqrt (∑ i : Fin d, (ℓ.val i : ℝ) ^ 2) from
            CylinderFourier.latticeNorm_eq_sqrt_sum ℓ.val, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ((ℓ.val i : ℝ)) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ jstar))
      have hσpos' : 0 < |(ℓ.val jstar : ℝ)| :=
        lt_of_lt_of_le (div_pos hκpos_rmag (mul_pos (by norm_num) hsqrtd)) hjstar
      have hσ_ub : |(ℓ.val jstar : ℝ)| ≤ (202 / 100) * rmag (kvec k) := le_trans hcoordle hhigh
      have hamp' : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) hℓpos.le
      have hratio' : rmag (kvec k) / rmag (kvec ℓ) ≤ 100 / 99 := by
        rw [div_le_iff₀ hℓpos]; linarith [hkres]
      -- `mixedBracket k.val (modeVel t k)` is `AnalysisBase`'s on-line bracket
      -- `mixedBracket k (t • latticeToEuclidean k)` (by `rfl`), so `FrequencyLine`'s
      -- `mul_latticeNorm_le_mixedBracket_onLine` gives `|k|·t ≤ ⟨k, kt⟩` directly.
      have hA' : rmag (kvec k) * t ≤ mixedBracket k.val (modeVel t k) := by
        rw [rmag_kvec_eq_latMag, mul_comm]
        exact CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine t k.val
      have hndich' : |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| = 0 ∨
          1 ≤ |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| := by
        rcases eq_or_ne (k.val jstar) (ℓ.val jstar) with h | h
        · left; rw [h]; simp
        · right
          have hz : 1 ≤ |k.val jstar - ℓ.val jstar| := Int.one_le_abs (sub_ne_zero.mpr h)
          calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
            _ ≤ ((|k.val jstar - ℓ.val jstar| : ℤ) : ℝ) := by exact_mod_cast hz
            _ = |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| := by rw [Int.cast_abs, Int.cast_sub]
      have hSEB := scalar_echo_bound (d := d) hd P (s := s) (a := P.a) (c := c) (t := t)
        (κ := rmag (kvec k)) (σ := |(ℓ.val jstar : ℝ)|)
        (kj := (k.val jstar : ℝ)) (ℓj := (ℓ.val jstar : ℝ))
        (A := mixedBracket k.val (modeVel t k))
        (ratioAmp := rmag (kvec k) / rmag (kvec ℓ))
        (n := |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)|)
        hs hs1 P.ha_lo ha' hc ht (one_le_rmag_kvec k) hjstar hσ_ub hσpos' hamp' hratio' hA'
        rfl (abs_nonneg _) rfl rfl hndich'
      set SPEC : ℝ := ∏ i ∈ Finset.univ.erase jstar,
          Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s) with hSPECdef
      have hSPECnn : 0 ≤ SPEC := Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
      have hSmeas : MeasurableSet (Set.Icc (t / 2) t ∩ Res t k ℓ) :=
        measurableSet_Icc.inter (measurableSet_Res t k ℓ)
      have hSsub : Set.Icc (t / 2) t ∩ Res t k ℓ ⊆ Set.Icc (t / 2) t := Set.inter_subset_left
      -- pointwise majorant bound
      have hptwise : ∀ τ ∈ Set.Icc (t / 2) t, rowMajorant P s c t k ℓ τ
          ≤ (2 ^ P.b * SPEC) * echoScalarG P s c t (rmag (kvec k) / rmag (kvec ℓ))
              (k.val jstar : ℝ) (ℓ.val jstar : ℝ) (mixedBracket k.val (modeVel t k)) τ := by
        intro τ hτ
        obtain ⟨hτlo, hτhi⟩ := hτ
        have htmτ : 0 ≤ t - τ := by linarith
        have hsplit : Real.exp (-(c * P.lamInf)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ ∏ j : Fin d, Real.exp (-(c * P.lamInf / (d : ℝ))
                * coordBracket ((k.val - ℓ.val) j : ℝ) ((modeVel t k - modeVel τ ℓ) j) ^ s) :=
          exp_neg_mixedBracket_rpow_le_prod hd hs0.le hβpos.le (k.val - ℓ.val)
            (modeVel t k - modeVel τ ℓ)
        have hprodsplit : (∏ j : Fin d, Real.exp (-(c * P.lamInf / (d : ℝ))
              * coordBracket ((k.val - ℓ.val) j : ℝ) ((modeVel t k - modeVel τ ℓ) j) ^ s))
            = Real.exp (-(c * P.lamInf / (d : ℝ))
                * coordBracket ((k.val - ℓ.val) jstar : ℝ) ((modeVel t k - modeVel τ ℓ) jstar) ^ s)
              * ∏ i ∈ Finset.univ.erase jstar, Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) ^ s) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jstar)).symm
        have hc1 : ((k.val - ℓ.val) jstar : ℝ) = (k.val jstar : ℝ) - (ℓ.val jstar : ℝ) := by
          rw [Pi.sub_apply]; push_cast; ring
        have hc2 : (modeVel t k - modeVel τ ℓ) jstar
            = (k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ := by
          simp only [modeVel, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
            Pi.smul_apply, latticeToEuclidean_apply, smul_eq_mul]
          ring
        have hact : coordBracket ((k.val - ℓ.val) jstar : ℝ) ((modeVel t k - modeVel τ ℓ) jstar)
            = coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) := by rw [hc1, hc2]
        have hspec_le : (∏ i ∈ Finset.univ.erase jstar, Real.exp (-(c * P.lamInf / (d : ℝ))
              * coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) ^ s))
            ≤ SPEC := by
          rw [hSPECdef]
          apply Finset.prod_le_prod₀
          · intro i _; exact (Real.exp_pos _).le
          · intro i _
            apply Real.exp_le_exp.mpr
            have hcb : |((k.val - ℓ.val) i : ℝ)|
                ≤ coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) := by
              rw [coordBracket, ← Real.sqrt_sq_eq_abs]
              apply Real.sqrt_le_sqrt
              nlinarith [sq_nonneg ((modeVel t k - modeVel τ ℓ) i)]
            have hrpow : |((k.val - ℓ.val) i : ℝ)| ^ s
                ≤ coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) ^ s :=
              Real.rpow_le_rpow (abs_nonneg _) hcb hs0.le
            have hc'nn : 0 ≤ c * P.lamInf / (d : ℝ) := (div_pos hβpos hdR).le
            rw [neg_mul, neg_mul]
            exact neg_le_neg (mul_le_mul_of_nonneg_left hrpow hc'nn)
        have hexp_bound : Real.exp (-(c * P.lamInf)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ SPEC * Real.exp (-(c * P.lamInf / (d : ℝ))
                * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                    ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s) := by
          calc Real.exp (-(c * P.lamInf)
                * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
              ≤ ∏ j : Fin d, Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val - ℓ.val) j : ℝ)
                      ((modeVel t k - modeVel τ ℓ) j) ^ s) := hsplit
            _ = Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val - ℓ.val) jstar : ℝ)
                      ((modeVel t k - modeVel τ ℓ) jstar) ^ s)
                * ∏ i ∈ Finset.univ.erase jstar, Real.exp (-(c * P.lamInf / (d : ℝ))
                    * coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) ^ s) :=
                hprodsplit
            _ ≤ Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val - ℓ.val) jstar : ℝ)
                      ((modeVel t k - modeVel τ ℓ) jstar) ^ s)
                * SPEC := mul_le_mul_of_nonneg_left hspec_le (Real.exp_pos _).le
            _ = SPEC * Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                      ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s) := by rw [hact]; ring
        have hfacnn : 0 ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
            * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (div_nonneg (rmag_nonneg _) (rmag_nonneg _))) htmτ) (Real.exp_pos _).le
        unfold rowMajorant echoScalarG
        calc 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
            = (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s))
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := by ring
          _ ≤ (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s))
              * (SPEC * Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                      ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s)) :=
              mul_le_mul_of_nonneg_left hexp_bound hfacnn
          _ = (2 ^ P.b * SPEC) * (rmag (kvec k) / rmag (kvec ℓ) * (t - τ)
                * Real.exp (-(c * P.lamInf / (d : ℝ))
                    * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                        ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)) := by ring
      -- integrate the pointwise bound
      have hbound : (∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
          ≤ ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
              * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
              * ((∏ i ∈ Finset.univ.erase jstar,
                    Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
                 * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                     * |((k.val - ℓ.val) jstar : ℝ)| ^ s))) := by
        calc (∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
            ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, rowMajorant P s c t k ℓ τ) :=
              kernelE_setLIntegral_le_ofReal_of_subset P hc ht0 k ℓ hSmeas hSsub
          _ ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t, rowMajorant P s c t k ℓ τ) := by
              apply ENNReal.ofReal_le_ofReal
              exact setIntegral_mono_set (continuous_rowMajorant P s c t k ℓ).integrableOn_Icc
                ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _
                  (fun τ hτ => rowMajorant_nonneg P ht0 hτ k ℓ)))
                (Filter.EventuallySubset.of_subset hSsub)
          _ ≤ ENNReal.ofReal ((2 ^ P.b * SPEC)
                * (echoScalarConst P s c * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
                    * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                        * |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| ^ s))) := by
              apply ENNReal.ofReal_le_ofReal
              calc ∫ τ in Set.Icc (t / 2) t, rowMajorant P s c t k ℓ τ
                  ≤ ∫ τ in Set.Icc (t / 2) t, (2 ^ P.b * SPEC)
                      * echoScalarG P s c t (rmag (kvec k) / rmag (kvec ℓ))
                          (k.val jstar : ℝ) (ℓ.val jstar : ℝ)
                          (mixedBracket k.val (modeVel t k)) τ :=
                    setIntegral_mono_on (continuous_rowMajorant P s c t k ℓ).integrableOn_Icc
                      ((continuous_const.mul (continuous_echoScalarG P s c t
                        (rmag (kvec k) / rmag (kvec ℓ)) (k.val jstar : ℝ) (ℓ.val jstar : ℝ)
                        (mixedBracket k.val (modeVel t k)))).integrableOn_Icc)
                      measurableSet_Icc hptwise
                _ = (2 ^ P.b * SPEC)
                      * ∫ τ in Set.Icc (t / 2) t, echoScalarG P s c t
                          (rmag (kvec k) / rmag (kvec ℓ)) (k.val jstar : ℝ) (ℓ.val jstar : ℝ)
                          (mixedBracket k.val (modeVel t k)) τ := integral_const_mul _ _
                _ ≤ (2 ^ P.b * SPEC)
                      * (echoScalarConst P s c * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
                          * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                              * |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| ^ s)) :=
                    mul_le_mul_of_nonneg_left hSEB (mul_nonneg (by positivity) hSPECnn)
          _ = ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
                * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
                * ((∏ i ∈ Finset.univ.erase jstar,
                      Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
                   * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                       * |((k.val - ℓ.val) jstar : ℝ)| ^ s))) := by
              rw [hSPECdef]
              congr 1
              have hcast : ((k.val - ℓ.val) jstar : ℝ) = (k.val jstar : ℝ) - (ℓ.val jstar : ℝ) := by
                rw [Pi.sub_apply]; push_cast; ring
              rw [hcast]; ring
      exact le_trans hbound (Finset.single_le_sum
        (f := fun j : Fin d => ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
          * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
          * ((∏ i ∈ Finset.univ.erase j,
                Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
             * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))))
        (fun j _ => zero_le) (Finset.mem_univ jstar))
    · -- non-resonant slice: empty, contributes 0
      have hempty : Set.Icc (t / 2) t ∩ Res t k ℓ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro τ ⟨hτI, hτR⟩
        exact hres ⟨τ, hτI, hτR⟩
      rw [hempty, MeasureTheory.Measure.restrict_empty, MeasureTheory.lintegral_zero_measure]
      exact zero_le
  -- constants for `echo_core_bound`
  have hc''pos : 0 < c * P.lamInf / (4 * (d : ℝ)) := div_pos hβpos (mul_pos (by norm_num) hdR)
  have hcc : c * P.lamInf / (4 * (d : ℝ)) ≤ c * P.lamInf / (d : ℝ) :=
    div_le_div_of_nonneg_left hβpos.le hdR (by linarith [hdR])
  have hCstar_nn : 0 ≤ 2 ^ P.b * echoScalarConst P s c :=
    mul_nonneg (by positivity) (echoScalarConst_nonneg P s c hα)
  calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ∑' ℓ : Lat d, ∑ j : Fin d, ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
            * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))) :=
        ENNReal.tsum_le_tsum hperℓ
    _ = ∑ j : Fin d, ∑' ℓ : Lat d, ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
            * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ j : Fin d, ∑' m : LatticeVec d, ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
            * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |(m i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |(m j : ℝ)| ^ s))) := by
        apply Finset.sum_le_sum
        intro j _
        exact ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun m => ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c
            * rmag (kvec k) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |(m i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |(m j : ℝ)| ^ s))))
    _ ≤ ENNReal.ofReal (2 ^ P.b * echoScalarConst P s c * (d : ℝ)
          * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d) :=
        echo_core_bound hs0 hs1 P.ha_lo ha' hc''pos hcc hCstar_nn (one_le_rmag_kvec k)

/-! ### Small-time branch + row-bound assembly (M010.d)

The `t ≥ 1` region bounds (`echo_row_core_le`, `echo_row_regionO_le`) combine over
the window split into the row bound for `t ≥ 1`.  The small-time range `0 ≤ t < 1`
is a distinct cruder branch: the resonance geometry (`k_le_of_resonant`) is valid
for every `t > 0`, so we mirror the region structure but drop the gain through the
**always-valid** fallback (`GevreyRadius.lam_sub_ge_timegap_fallback`) instead of
the `t ≥ 1` timegap path, and use `t − τ ≤ t < 1` in place of the threshold.  The
deliverable `echo_row_bound` (`lemma_011`) is the resonant **row** bound uniform in
`t ≥ 0`, `k`.  The column bound and the row+column conjunction remain M011. -/

/-- **(Gain drop, small-time.)**  The gain `exp((λ(t) − λ(τ))·Aˢ) ≤ 1` on the
resonant window for **every** `0 ≤ t` (not just `t ≥ 1`).  `λ(τ) − λ(t) ≥ 0` from
the always-valid time-gap fallback (`lam_sub_ge_timegap_fallback`, whose RHS
`(δa/2)(t²−τ²)/⟨t⟩^(a+2) ≥ 0` since `τ ≤ t`), so the exponent is `≤ 0`. -/
theorem gain_le_one_fallback (P : LDParameters d) (s t τ A : ℝ)
    (ht0 : 0 ≤ t) (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (hA : 0 ≤ A) :
    Real.exp ((lam P t - lam P τ) * A ^ s) ≤ 1 := by
  have hgap := lam_sub_ge_timegap_fallback P ht0 hτ0 hτt
  have hnum : 0 ≤ (P.delta * P.a / 2) * (t ^ 2 - τ ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg P.hdelta.le P.ha_lo.le) (by norm_num))
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hτt) (by linarith : (0 : ℝ) ≤ t + τ)])
  have hden : 0 < jbr t ^ (P.a + 2) := Real.rpow_pos_of_pos (jbr_pos t) _
  have hnn : 0 ≤ lam P τ - lam P t := le_trans (div_nonneg hnum hden.le) hgap
  have hle0 : (lam P t - lam P τ) * A ^ s ≤ 0 := by
    nlinarith [mul_nonneg hnn (Real.rpow_nonneg hA s)]
  calc Real.exp ((lam P t - lam P τ) * A ^ s) ≤ Real.exp 0 := Real.exp_le_exp.mpr hle0
    _ = 1 := Real.exp_zero

/-- **Region-O exp-beats-poly sup constant, power 1 (small-time).**  For `γ > 0`,
`0 < s`, the profile `y ↦ y·e^{−γ(y/100)ˢ}` is bounded on `[0,∞)` by a finite
`C ≥ 0`.  For `y ≥ 1`, the Gevrey self-bound (`self_le_const_mul_exp_rpow`);
for `0 ≤ y < 1`, `y·e^{…} ≤ y < 1`. -/
theorem exists_regionO_sup_bound_pow1 {γ s : ℝ} (hγ : 0 < γ) (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → y * Real.exp (-γ * (y / 100) ^ s) ≤ C := by
  set γ' : ℝ := γ * (1 / 100 : ℝ) ^ s with hγ'
  have h100 : (0 : ℝ) < (1 / 100 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hγ'pos : 0 < γ' := by rw [hγ']; positivity
  obtain ⟨C₁, hC₁pos, hb⟩ := GevreyScalarInequalities.self_le_const_mul_exp_rpow
    (β := γ') (s := s) hγ'pos hs
  refine ⟨max C₁ 1, le_trans (by norm_num) (le_max_right _ _), fun y hy => ?_⟩
  rcases lt_or_ge y 1 with hy1 | hy1
  · -- 0 ≤ y < 1
    have hexp1 : Real.exp (-γ * (y / 100) ^ s) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have hpow : (0 : ℝ) ≤ (y / 100) ^ s := Real.rpow_nonneg (by linarith) s
      nlinarith [hpow, hγ.le]
    calc y * Real.exp (-γ * (y / 100) ^ s) ≤ y * 1 := mul_le_mul_of_nonneg_left hexp1 hy
      _ = y := mul_one y
      _ ≤ 1 := le_of_lt hy1
      _ ≤ max C₁ 1 := le_max_right _ _
  · -- y ≥ 1
    have hpow : (y / 100 : ℝ) ^ s = y ^ s * (1 / 100 : ℝ) ^ s := by
      rw [show (y / 100 : ℝ) = y * (1 / 100) by ring, Real.mul_rpow hy (by norm_num)]
    have hyeq : y * Real.exp (-γ * (y / 100) ^ s) = y * Real.exp (-γ' * y ^ s) := by
      rw [hpow, hγ']; congr 2; ring
    have hstep : y * Real.exp (-γ' * y ^ s) ≤ C₁ := by
      have h := mul_le_mul_of_nonneg_right (hb y hy1) (Real.exp_pos (-γ' * y ^ s)).le
      rwa [mul_assoc, ← Real.exp_add,
        show γ' * y ^ s + -γ' * y ^ s = 0 by ring, Real.exp_zero, mul_one] at h
    rw [hyeq]; exact le_trans hstep (le_max_left _ _)

/-- **(Gain-dropped row majorant.)**  On the resonant window (`0 ≤ t`) the row
majorant is `≤` its gain-free part (gain `≤ 1` via the always-valid
`gain_le_one_fallback`).  Feeds the small-time per-`ℓ` bounds. -/
theorem rowMajorant_le_dropGain (P : LDParameters d) {s c t τ : ℝ}
    (ht0 : 0 ≤ t) (hτ : τ ∈ Set.Icc (t / 2) t) (k ℓ : Lat d) :
    rowMajorant P s c t k ℓ τ
      ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := by
  obtain ⟨hτlo, hτhi⟩ := hτ
  have hτ0 : 0 ≤ τ := by linarith
  have hgain : Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) ≤ 1 :=
    gain_le_one_fallback P s t τ (mixedBracket k.val (modeVel t k)) ht0 hτ0 hτhi
      (mixedBracket_nonneg _ _)
  have hbase_nn : 0 ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
      * Real.exp (-(c * P.lamInf) * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (div_nonneg (rmag_nonneg _) (rmag_nonneg _))) (by linarith)) (Real.exp_pos _).le
  unfold rowMajorant
  exact mul_le_of_le_one_right hbase_nn hgain

/-- **(Row window decomposition.)**  `echoRowSum` splits as the sum of the
resonant-core (`Res`) and off-resonant (`RegionO`) window masses, per `ℓ` via the
disjoint measurable partition `row_window_split` and `lintegral_union`. -/
theorem echoRowSum_split (P : LDParameters d) (s c t : ℝ) (k : Lat d) :
    echoRowSum P s c t k
      = (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        + (∑' ℓ : Lat d,
            ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ) := by
  unfold echoRowSum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro ℓ
  have hdisj : Disjoint (Set.Icc (t / 2) t ∩ Res t k ℓ) (Set.Icc (t / 2) t ∩ RegionO t k ℓ) := by
    rw [Set.disjoint_left]
    rintro τ ⟨_, hR⟩ ⟨_, hO⟩
    simp only [Res, RegionO, Set.mem_setOf_eq] at hR hO
    exact absurd hR (not_lt.mpr hO)
  conv_lhs => rw [row_window_split t k ℓ]
  rw [MeasureTheory.lintegral_union (measurableSet_Icc.inter (measurableSet_RegionO t k ℓ)) hdisj]

/-- **(Small-time row bound, `0 < t < 1`.)**  For `k ≠ 0` and `0 < t < 1`,
`echoRowSum` is bounded by an absolute constant.  Route: the window split, the
gain-dropped majorant, the resonance geometry (valid for all `t > 0`),
subadditivity, and the two `echoLatConstD` lattice tails, with the `t − τ ≤ t < 1`
crude time control replacing the `t ≥ 1` threshold. -/
theorem echo_row_smalltime_le (P : LDParameters d) {s c t : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) (htpos : 0 < t) (ht1 : t ≤ 1) {C_O : ℝ} (hC_Onn : 0 ≤ C_O)
    (hC_O : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-(c * P.lamInf / 2) * (y / 100) ^ s) ≤ C_O)
    (k : Lat d) :
    echoRowSum P s c t k
      ≤ ENNReal.ofReal (2 ^ P.b * (100 / 99 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s
          + 2 ^ P.b * (C_O / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : 0 < c * P.lamInf := mul_pos hc hlamInf
  have ht0 : 0 ≤ t := htpos.le
  have h2b : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
  set Ares : ℝ := 2 ^ P.b * (100 / 99 / 8) with hAres
  set AO : ℝ := 2 ^ P.b * (C_O / 8) with hAO
  have hAresnn : 0 ≤ Ares := by rw [hAres]; positivity
  have hAOnn : 0 ≤ AO := by rw [hAO]; positivity
  have hinj : Function.Injective (fun ℓ : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h2 : k.val i - a.val i = k.val i - b.val i := by
      have := congrFun hab i; simpa only [Pi.sub_apply] using this
    omega
  have hInt_Icc : (∫ τ in Set.Icc (t / 2) t, (t - τ)) = t ^ 2 / 8 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : t / 2 ≤ t),
      intervalIntegral.integral_comp_sub_left (fun x => x) t, integral_id]
    ring
  have hIntS_le : ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Set.Icc (t / 2) t →
      (∫ τ in S, (t - τ)) ≤ t ^ 2 / 8 := by
    intro S hSm hSsub
    rw [← hInt_Icc]
    refine setIntegral_mono_set
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc ?_ (Filter.EventuallySubset.of_subset hSsub)
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun τ hτ => sub_nonneg.mpr (Set.mem_Icc.mp hτ).2)
  -- Resonant-core per-ℓ bound
  have hperℓ_res : ∀ ℓ : Lat d,
      ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
    intro ℓ
    have hSmeas : MeasurableSet (Set.Icc (t / 2) t ∩ Res t k ℓ) :=
      measurableSet_Icc.inter (measurableSet_Res t k ℓ)
    have hSsub : Set.Icc (t / 2) t ∩ Res t k ℓ ⊆ Set.Icc (t / 2) t := Set.inter_subset_left
    by_cases hres : ∃ τ ∈ Set.Icc (t / 2) t,
        rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t
    · have hℓpos : 0 < rmag (kvec ℓ) := lt_of_lt_of_le one_pos (one_le_rmag_kvec ℓ)
      have hkl : rmag (kvec k) ≤ (100 / 99) * rmag (kvec ℓ) := k_le_of_resonant t htpos k ℓ hres
      have hratio : rmag (kvec k) / rmag (kvec ℓ) ≤ 100 / 99 := by
        rw [div_le_iff₀ hℓpos]; linarith [hkl]
      have hpt : ∀ τ ∈ Set.Icc (t / 2) t ∩ Res t k ℓ,
          rowMajorant P s c t k ℓ τ
            ≤ (2 ^ P.b * (100 / 99) * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s))
              * (t - τ) := by
        intro τ hτ
        obtain ⟨hτlo, hτhi⟩ := hSsub hτ
        have htmτ : 0 ≤ t - τ := by linarith
        have hdrop := rowMajorant_le_dropGain (s := s) (c := c) P ht0 (hSsub hτ) k ℓ
        have hsplit : (1 / 2) * (latMag (k.val - ℓ.val) ^ s
              + rmag (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s :=
          half_add_rpow_le_mixedBracket_rpow hs.le (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ)
        have hexpsplit : Real.exp (-(c * P.lamInf)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hsplit, hβ.le,
            Real.rpow_nonneg (rmag_nonneg (modeVel t k - modeVel τ ℓ)) s]
        have hcoef : 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ 2 ^ P.b * (100 / 99)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio h2b) hexpsplit (Real.exp_pos _).le
            (by positivity)
        calc rowMajorant P s c t k ℓ τ
            ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := hdrop
          _ = (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) * (t - τ) := by
              ring
          _ ≤ (2 ^ P.b * (100 / 99)
                * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) * (t - τ) :=
              mul_le_mul_of_nonneg_right hcoef htmτ
      calc ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ
          ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, rowMajorant P s c t k ℓ τ) :=
            kernelE_setLIntegral_le_ofReal_of_subset P hc ht0 k ℓ hSmeas hSsub
        _ ≤ ENNReal.ofReal
              (Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
            apply ENNReal.ofReal_le_ofReal
            calc ∫ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, rowMajorant P s c t k ℓ τ
                ≤ ∫ τ in Set.Icc (t / 2) t ∩ Res t k ℓ,
                    (2 ^ P.b * (100 / 99)
                      * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) * (t - τ) := by
                  apply setIntegral_mono_on
                  · exact ((continuous_rowMajorant P s c t k ℓ).integrableOn_Icc).mono_set hSsub
                  · exact ((continuous_const.mul
                      (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set hSsub
                  · exact hSmeas
                  · exact hpt
                _ = (2 ^ P.b * (100 / 99)
                      * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s))
                    * ∫ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, (t - τ) := integral_const_mul _ _
                _ ≤ (2 ^ P.b * (100 / 99)
                      * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s))
                    * (t ^ 2 / 8) :=
                    mul_le_mul_of_nonneg_left (hIntS_le _ hSmeas hSsub) (by positivity)
                _ ≤ Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
                    rw [hAres]
                    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht1, ht0]
                    have hEnn : (0 : ℝ)
                        ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) :=
                      (Real.exp_pos _).le
                    have hkey : 2 ^ P.b * (100 / 99)
                          * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                          * (t ^ 2 / 8)
                        = (2 ^ P.b * (100 / 99 / 8)
                            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s))
                          * t ^ 2 := by
                      ring
                    rw [hkey]
                    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h2b
                      (by norm_num : (0 : ℝ) ≤ 100 / 99 / 8)) hEnn)
                      (show (0 : ℝ) ≤ 1 - t ^ 2 by linarith [ht2])]
    · have hempty : Set.Icc (t / 2) t ∩ Res t k ℓ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro τ ⟨hτI, hτR⟩
        exact hres ⟨τ, hτI, hτR⟩
      rw [hempty, MeasureTheory.Measure.restrict_empty, MeasureTheory.lintegral_zero_measure]
      exact zero_le
  -- Off-resonant per-ℓ bound
  have hperℓ_O : ∀ ℓ : Lat d,
      ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
    intro ℓ
    have hk1 : 1 ≤ rmag (kvec k) := one_le_rmag_kvec k
    have hℓ1 : 1 ≤ rmag (kvec ℓ) := one_le_rmag_kvec ℓ
    have hK0 : 0 ≤ rmag (kvec k) := by linarith
    have hLpos : 0 < rmag (kvec ℓ) := by linarith
    have hSmeas : MeasurableSet (Set.Icc (t / 2) t ∩ RegionO t k ℓ) :=
      measurableSet_Icc.inter (measurableSet_RegionO t k ℓ)
    have hSsub : Set.Icc (t / 2) t ∩ RegionO t k ℓ ⊆ Set.Icc (t / 2) t := Set.inter_subset_left
    have hpt : ∀ τ ∈ Set.Icc (t / 2) t ∩ RegionO t k ℓ,
        rowMajorant P s c t k ℓ τ
          ≤ (2 ^ P.b * rmag (kvec k)
              * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
            * (t - τ) := by
      intro τ hτ
      obtain ⟨hτlo, hτhi⟩ := hSsub hτ
      have htmτ : 0 ≤ t - τ := by linarith
      have hdrop := rowMajorant_le_dropGain (s := s) (c := c) P ht0 (hSsub hτ) k ℓ
      have hsplit : (1 / 2) * (latMag (k.val - ℓ.val) ^ s
            + rmag (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s :=
        half_add_rpow_le_mixedBracket_rpow hs.le (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ)
      have hexpsplit : Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hsplit, hβ.le]
      have hWlow : (1 / 100) * rmag (kvec k) * t ≤ rmag (modeVel t k - modeVel τ ℓ) := hτ.2
      have hWlow0 : (0 : ℝ) ≤ (1 / 100) * rmag (kvec k) * t := by positivity
      have hWrpow : ((1 / 100) * rmag (kvec k) * t) ^ s
          ≤ rmag (modeVel t k - modeVel τ ℓ) ^ s := Real.rpow_le_rpow hWlow0 hWlow hs.le
      have hexpW : Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s) := by
        apply Real.exp_le_exp.mpr; nlinarith [hWrpow, hβ.le]
      have hratio : rmag (kvec k) / rmag (kvec ℓ) ≤ rmag (kvec k) := by
        rw [div_le_iff₀ hLpos]; nlinarith [hK0, hℓ1]
      have hexp_final : Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s) :=
        le_trans hexpsplit (mul_le_mul_of_nonneg_left hexpW (Real.exp_pos _).le)
      have hcoef : 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf)
                * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ 2 ^ P.b * rmag (kvec k)
            * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio h2b) hexp_final (Real.exp_pos _).le
          (by positivity)
      calc rowMajorant P s c t k ℓ τ
          ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := hdrop
        _ = (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) * (t - τ) := by
            ring
        _ ≤ (2 ^ P.b * rmag (kvec k)
              * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
              * (t - τ) :=
            mul_le_mul_of_nonneg_right hcoef htmτ
    calc ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, rowMajorant P s c t k ℓ τ) :=
          kernelE_setLIntegral_le_ofReal_of_subset P hc ht0 k ℓ hSmeas hSsub
      _ ≤ ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, rowMajorant P s c t k ℓ τ
              ≤ ∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ,
                  (2 ^ P.b * rmag (kvec k)
                    * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                      * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                    * (t - τ) := by
                apply setIntegral_mono_on
                · exact ((continuous_rowMajorant P s c t k ℓ).integrableOn_Icc).mono_set hSsub
                · exact ((continuous_const.mul
                    (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set hSsub
                · exact hSmeas
                · exact hpt
              _ = (2 ^ P.b * rmag (kvec k)
                    * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                      * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                  * ∫ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, (t - τ) := integral_const_mul _ _
              _ ≤ (2 ^ P.b * rmag (kvec k)
                    * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                      * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                  * (t ^ 2 / 8) :=
                  mul_le_mul_of_nonneg_left (hIntS_le _ hSmeas hSsub) (by positivity)
              _ ≤ AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
                  rw [hAO]
                  have hEm0 : (0 : ℝ)
                      ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) :=
                    (Real.exp_pos _).le
                  have hEW0 : (0 : ℝ)
                      ≤ Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s) :=
                    (Real.exp_pos _).le
                  have hyeq : ((rmag (kvec k) * t) / 100) ^ s
                      = ((1 / 100) * rmag (kvec k) * t) ^ s := by congr 1; ring
                  have hCy := hC_O (rmag (kvec k) * t) (by positivity)
                  rw [hyeq] at hCy
                  have hKt2 : rmag (kvec k) * t ^ 2 ≤ rmag (kvec k) * t := by
                    nlinarith [mul_nonneg (mul_nonneg hK0 htpos.le)
                      (show (0 : ℝ) ≤ 1 - t by linarith [ht1])]
                  have hstep : rmag (kvec k) * t ^ 2
                        * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)
                      ≤ C_O :=
                    le_trans (mul_le_mul_of_nonneg_right hKt2 hEW0) hCy
                  have hcoefnn : (0 : ℝ)
                      ≤ 2 ^ P.b
                        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) / 8 := by
                    positivity
                  calc (2 ^ P.b * rmag (kvec k)
                          * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                            * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                        * (t ^ 2 / 8)
                      = (rmag (kvec k) * t ^ 2
                          * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s))
                        * (2 ^ P.b
                            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) / 8) := by
                        ring
                    _ ≤ C_O
                        * (2 ^ P.b
                            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) / 8) :=
                        mul_le_mul_of_nonneg_right hstep hcoefnn
                    _ = 2 ^ P.b * (C_O / 8)
                        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by ring
  -- assemble
  rw [echoRowSum_split P s c t k]
  have hRes : (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
    calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ∑' ℓ : Lat d,
            ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
          ENNReal.tsum_le_tsum hperℓ_res
      _ ≤ ∑' m : LatticeVec d,
            ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun m => ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)))
      _ = ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
          echo_regionO_tsum hβ hs hs1 hAresnn
  have hReg : (∑' ℓ : Lat d,
        ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
    calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ∑' ℓ : Lat d,
            ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
          ENNReal.tsum_le_tsum hperℓ_O
      _ ≤ ∑' m : LatticeVec d,
            ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun m => ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)))
      _ = ENNReal.ofReal (AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
          echo_regionO_tsum hβ hs hs1 hAOnn
  calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        + (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (t / 2) t ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s)
          + ENNReal.ofReal (AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
        add_le_add hRes hReg
    _ = ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s
          + AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
        (ENNReal.ofReal_add (mul_nonneg hAresnn (echoLatConstD_nonneg _ _))
          (mul_nonneg hAOnn (echoLatConstD_nonneg _ _))).symm

/-- **(M010 deliverable, `lemma_011`.)**  The resonant **row** mass `echoRowSum` is
bounded by an absolute constant, uniformly in `t ≥ 0` and the nonzero mode `k`.
For `t ≥ 1` the window split feeds the landed resonant-core (`echo_row_core_le`,
covering the diagonal `m = 0` term) and off-resonant (`echo_row_regionO_le`)
bounds; for `0 ≤ t < 1` the small-time branch (`echo_row_smalltime_le`, via the
always-valid gain fallback) supplies a separate absolute constant; `t = 0` is
trivial (`[0,0]` has measure zero).  The column bound and the row+column
existential conjunction are M011. -/
theorem echo_row_bound (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ k : Lat d,
      echoRowSum P s c t k ≤ ENNReal.ofReal C := by
  have hs0 : 0 < s := by linarith
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : 0 < c * P.lamInf := mul_pos hc hlamInf
  have hα : 0 ≤ echoAlpha s P.a :=
    le_of_lt (lt_trans zero_lt_one (one_lt_echoAlpha P.ha_lo hs1 ha'))
  obtain ⟨C_O2, hC_O2nn, hC_O2⟩ :=
    exists_regionO_sup_bound (γ := c * P.lamInf / 2) (s := s) (by linarith) hs0
  obtain ⟨C_O1, hC_O1nn, hC_O1⟩ :=
    exists_regionO_sup_bound_pow1 (γ := c * P.lamInf / 2) (s := s) (by linarith) hs0
  set Cbig : ℝ := 2 ^ P.b * echoScalarConst P s c * (d : ℝ)
      * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d
      + 2 ^ P.b * (C_O2 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s with hCbig
  set Csmall : ℝ := 2 ^ P.b * (100 / 99 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s
      + 2 ^ P.b * (C_O1 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s with hCsmall
  have hCbignn : 0 ≤ Cbig := by
    rw [hCbig]
    have h1 : 0 ≤ 2 ^ P.b * echoScalarConst P s c * (d : ℝ)
        * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (echoScalarConst_nonneg P s c hα))
        (by positivity)) (pow_nonneg (echoLatConst1_nonneg _ _) d)
    have h2 : 0 ≤ 2 ^ P.b * (C_O2 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (echoLatConstD_nonneg _ _)
    linarith
  have hCsmallnn : 0 ≤ Csmall := by
    rw [hCsmall]
    have h1 : 0 ≤ 2 ^ P.b * (100 / 99 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s :=
      mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (echoLatConstD_nonneg _ _)
    have h2 : 0 ≤ 2 ^ P.b * (C_O1 / 8) * echoLatConstD (d := d) (c * P.lamInf / 2) s :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) (echoLatConstD_nonneg _ _)
    linarith
  refine ⟨Cbig + Csmall, by linarith, fun t ht0 k => ?_⟩
  rcases lt_or_ge t 1 with htlt | htge
  · -- small-time (0 ≤ t < 1)
    rcases eq_or_lt_of_le ht0 with hteq | htpos
    · -- t = 0: window [0,0] has measure zero
      have hzero : echoRowSum P s c t k = 0 := by
        unfold echoRowSum
        rw [← hteq]
        simp only [zero_div]
        rw [show Set.Icc (0 : ℝ) 0 = {0} by simp]
        simp [MeasureTheory.Measure.restrict_singleton]
      rw [hzero]
      exact zero_le
    · -- 0 < t < 1
      have hsm := echo_row_smalltime_le P hc hs0 hs1 htpos htlt.le hC_O1nn hC_O1 k
      refine le_trans hsm (ENNReal.ofReal_le_ofReal ?_)
      rw [← hCsmall]
      linarith [hCbignn]
  · -- t ≥ 1
    rw [echoRowSum_split P s c t k]
    have hcore := echo_row_core_le P hd hc hs hs1 ha' htge k
    have hregO := echo_row_regionO_le P hc hs0 hs1 htge hC_O2nn hC_O2 k
    refine le_trans (add_le_add hcore hregO) ?_
    rw [← ENNReal.ofReal_add
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (echoScalarConst_nonneg P s c hα))
        (by positivity)) (pow_nonneg (echoLatConst1_nonneg _ _) d))
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (echoLatConstD_nonneg _ _))]
    apply ENNReal.ofReal_le_ofReal
    rw [← hCbig]
    linarith [hCsmallnn]

end LandauDamping.Echo
