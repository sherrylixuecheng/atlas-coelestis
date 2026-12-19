import LandauDamping.Echo.Row

/-!
# Column far-tail setup and Gram geometry (M011.g, M011.b, M005.l)

The column per-mode majorant and `∫⁻` bridge on the far tail `[2τ,∞)`, the
off-resonant drift lower bounds there, and the Gram-determinant geometry with its
affine master identity.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

As in `Echo/Row.lean`, the drift vector `kt − ℓτ = modeVel t k - modeVel τ ℓ` and the
gain bracket's argument live in `EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than
the source's sup-normed `PDEGeometry.X d = Fin d → ℝ`.  Statements are verbatim modulo that
re-typing; the only re-typed *signature* is the convenience unfolding `rmag_sq`, whose argument
moves from `Fin d → ℝ` to `EuclideanSpace ℝ (Fin d)` (the space `rmag` is defined on).  Its proof
now goes through `EuclideanSpace.norm_eq` instead of unfolding a bare `Real.sqrt (∑ …)`.

The two other proof-step differences are the coordinate readings
`kvec k i = (k.val i : ℝ)` and `(modeVel t k - modeVel τ ℓ) i = t·kᵢ − τ·ℓᵢ`, which the source
got from `simp only [kvec]` / `simp only [modeVel, Pi.sub_apply]` and which here route through
`CylinderFourier.latticeToEuclidean_apply` plus the `WithLp` `ofLp` congruences.

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/ColumnSetup.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Column per-mode majorant + `∫⁻` bridge on the far tail `[2τ,∞)` (M011.g)

The **column** half of the deliverable integrates the kernel in the *output* time
`t` over the unbounded far-tail window `Set.Ici (2*τ) = [2τ,∞)` (source domain
`∫_{2τ}^∞`), at fixed source time `τ` and inner mode `ℓ`, summing over `k`.  This
section performs the pure *reduction* step, mirroring the row `rowMajorant` / `∫⁻`
bridge scaffolding (M010.a) but adapted to the fixed-`τ`, varying-`t` orientation.

**Gain-RETAINING (M011.g, human decision A).**  The previous gain-dropped column
majorant had a `∫_{[2τ,∞)}` integral that is NOT `τ`-uniformly bounded (it blows up
`~ τ^{b+1}` at the in-tail resonance dip `t* = (|ℓ|/|k|)·τ`), which is fatal for the
`τ`-uniform Schur bound.  The corrected majorant KEEPS the gain factor
`exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ)` verbatim; the `τ`-decay it supplies at the dip is what
kills the blow-up (M011.h/M011.j).  Compared to `Sch` this majorant:

* reduces the `⟨t⟩^b/⟨τ⟩^b` time-weight ratio to `⟨t⟩^b` (dropping `⟨τ⟩^b ≥ 1`
  via `one_le_jbr` + `div_le_self`; `τ` is now fixed and `t` unbounded, so no `2^b`
  window constant is available);
* reduces the amplitude to `|k|/|ℓ|` (`amp_le_ratio`) — the `1/|ℓ|` is *kept*
  (not further bounded by `|k|`) for the `ℓ`-uniform `k`-sum in M011.k;
* **keeps the gain** `exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ)` verbatim (NO `gain_le_one_fallback`);
* lowers the Gevrey drift rate from `c·λ(τ)` to the floor `c·λ_∞`
  (`exp_neg_lam_le_lamInf`), which only strengthens the decay.

Because the gain is identical on both sides, the pointwise bound is a plain
`mul_le_mul` with the (nonnegative) common gain factor — no `gain ≤ 1` step.

No far-tail convergence analysis happens here; integrability of `echoColMajorantG`
on `[2τ,∞)` is the M011.j obligation and enters the bridge as a hypothesis.
-/

/-- The per-`(τ,ℓ,k)` **gain-retaining column majorant** of the concrete kernel, as
a function of the output time `t`:
`(|k|/|ℓ|) · ⟨t⟩^b · (t−τ) · exp(-(c·λ_∞)·⟨k−ℓ, kt−ℓτ⟩ˢ) · exp((λ(t)−λ(τ))·⟨k, kt⟩ˢ)`.
Amplitude reduced to the length ratio, `⟨τ⟩^b ≥ 1` dropped, drift rate lowered to the
`τ`-independent floor `λ_∞`, and — crucially, unlike the superseded gain-dropped
majorant — the **gain factor kept verbatim**.  It dominates `Sch` on the support
`τ ≤ t` (`Sch_le_echoColMajorantG`). -/
noncomputable def echoColMajorantG (P : LDParameters d) (s c τ : ℝ) (ℓ k : Lat d) (t : ℝ) : ℝ :=
  (rmag (kvec k) / rmag (kvec ℓ)) * jbr t ^ P.b * (t - τ)
    * Real.exp (-(c * P.lamInf)
        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
    * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)

/-- The gain-retaining column majorant is nonnegative on the support `τ ≤ t` (there
`t − τ ≥ 0`; every other factor is nonnegative unconditionally). -/
theorem echoColMajorantG_nonneg (P : LDParameters d) {s c τ t : ℝ} (hτt : τ ≤ t) (ℓ k : Lat d) :
    0 ≤ echoColMajorantG P s c τ ℓ k t := by
  unfold echoColMajorantG
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · exact div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  · exact Real.rpow_nonneg (jbr_pos t).le _
  · linarith
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

/-- **(Gain-retaining column majorant.)**  On the support `0 ≤ τ ≤ t` the concrete
kernel is dominated by `echoColMajorantG`.  Assemble: `⟨t⟩^b/⟨τ⟩^b ≤ ⟨t⟩^b` (drop
`⟨τ⟩^b ≥ 1` via `one_le_jbr` and `div_le_self`), `amp k ℓ ≤ |k|/|ℓ|`
(`amp_le_ratio`), and the λ-floor drift reduction (`exp_neg_lam_le_lamInf`).  The
gain factor is identical on both sides, so it survives a plain `mul_le_mul` with the
(nonnegative) common gain; no `gain ≤ 1` step is needed.  All factors are
nonnegative, so the product is monotone. -/
theorem Sch_le_echoColMajorantG (P : LDParameters d) {s c τ t : ℝ} (hc : 0 < c)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (k ℓ : Lat d) :
    Sch P s c t τ k ℓ ≤ echoColMajorantG P s c τ ℓ k t := by
  have htau : (0 : ℝ) ≤ t - τ := by linarith
  have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
  unfold Sch echoColMajorantG
  rw [if_pos hτt]
  set MB := mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) with hMB
  set MB2 := mixedBracket k.val (modeVel t k) with hMB2
  have hMBnn : 0 ≤ MB ^ s := Real.rpow_nonneg (mixedBracket_nonneg _ _) s
  -- `⟨t⟩^b/⟨τ⟩^b ≤ ⟨t⟩^b` because `⟨τ⟩^b ≥ 1`
  have hjt0 : (0 : ℝ) ≤ jbr t ^ P.b := Real.rpow_nonneg (jbr_pos t).le _
  have hjτ1 : (1 : ℝ) ≤ jbr τ ^ P.b := by
    calc (1 : ℝ) = 1 ^ P.b := (Real.one_rpow _).symm
      _ ≤ jbr τ ^ P.b := Real.rpow_le_rpow (by norm_num) (one_le_jbr τ) hb0
  have h1 : jbr t ^ P.b / jbr τ ^ P.b ≤ jbr t ^ P.b := div_le_self hjt0 hjτ1
  have h2 : amp k ℓ ≤ rmag (kvec k) / rmag (kvec ℓ) := amp_le_ratio k ℓ
  have h4 : Real.exp (-(c * lam P τ) * MB ^ s) ≤ Real.exp (-(c * P.lamInf) * MB ^ s) :=
    exp_neg_lam_le_lamInf P hc hMBnn τ
  have h2nn : 0 ≤ amp k ℓ := by
    unfold amp; exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hg2nn : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
  -- combine the first two factors, reordering `⟨t⟩^b·(|k|/|ℓ|)` to `(|k|/|ℓ|)·⟨t⟩^b`
  have c1 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
      ≤ rmag (kvec k) / rmag (kvec ℓ) * jbr t ^ P.b := by
    calc jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ
        ≤ jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) := mul_le_mul h1 h2 h2nn hjt0
      _ = rmag (kvec k) / rmag (kvec ℓ) * jbr t ^ P.b := mul_comm _ _
  have c2 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ)
      ≤ rmag (kvec k) / rmag (kvec ℓ) * jbr t ^ P.b * (t - τ) :=
    mul_le_mul_of_nonneg_right c1 htau
  have c3 : jbr t ^ P.b / jbr τ ^ P.b * amp k ℓ * (t - τ) * Real.exp (-(c * lam P τ) * MB ^ s)
      ≤ rmag (kvec k) / rmag (kvec ℓ) * jbr t ^ P.b * (t - τ)
          * Real.exp (-(c * P.lamInf) * MB ^ s) :=
    mul_le_mul c2 h4 (Real.exp_pos _).le (mul_nonneg (mul_nonneg hg2nn hjt0) htau)
  exact mul_le_mul_of_nonneg_right c3 (Real.exp_pos _).le

/-- **(∫⁻ bridge, column far tail, gain-retaining.)**  The `ℝ≥0∞ ↔ ℝ` seam for the
column: the far-tail `lintegral` (in the output time `t` over `[2τ,∞)`) of the
concrete kernel is bounded by `ofReal` of the ordinary integral of
`echoColMajorantG`.  Route: pointwise `ofReal` monotonicity of
`Sch ≤ echoColMajorantG` on the support (`Sch_le_echoColMajorantG`; on `[2τ,∞)`,
`τ ≤ 2τ ≤ t` needs `τ ≥ 0`), then `ofReal_integral_eq_lintegral_ofReal` on the
majorant, which is nonnegative there.  Integrability of the majorant on the
*unbounded* window is supplied as a hypothesis (discharged in M011.j), unlike the
compact-window row bridge. -/
theorem kernelE_colG_setLIntegral_le_ofReal (P : LDParameters d) {s c : ℝ} (hc : 0 < c)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (k ℓ : Lat d)
    (hint : IntegrableOn (fun t => echoColMajorantG P s c τ ℓ k t) (Set.Ici (2 * τ)) volume) :
    ∫⁻ t in Set.Ici (2 * τ), kernelE (Sch P s c) t τ k ℓ
      ≤ ENNReal.ofReal (∫ t in Set.Ici (2 * τ), echoColMajorantG P s c τ ℓ k t) := by
  have hτ2 : τ ≤ 2 * τ := by linarith
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ici (2 * τ))]
      (fun t => echoColMajorantG P s c τ ℓ k t) :=
    (ae_restrict_iff' measurableSet_Ici).mpr
      (ae_of_all _ fun t ht =>
        echoColMajorantG_nonneg P (le_trans hτ2 (Set.mem_Ici.mp ht)) ℓ k)
  rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
  apply lintegral_mono_ae
  refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht => ?_)
  rw [kernelE_Sch]
  exact ENNReal.ofReal_le_ofReal
    (Sch_le_echoColMajorantG P hc hτ0 (le_trans hτ2 (Set.mem_Ici.mp ht)) k ℓ)

/-! ### Off-resonant drift lower bounds on the far tail `[2τ,∞)` (`lemma_003`, M011.b)

The far-tail column integral of M011.c consumes two geometric facts about the
drift `η(t) = kt − ℓτ` at fixed source data `(τ, ℓ)`, viewed as a function of the
output time `t`:

* **The bracket split (G2, load-bearing).**  The Gevrey factor of `echoColMajorant`
  carries the *joint* mixed bracket `⟨k−ℓ, kt−ℓτ⟩`.  Via the landed averaging bound
  `half_add_rpow_le_mixedBracket_rpow` (`lemma_004`) it splits into a product of a
  **`t`-independent `k`-decay** factor `exp(-(β/2)|k−ℓ|ˢ)` (feeds the `k`-sum,
  M011.e) and a **`t`-decay** factor `exp(-(β/2)|kt−ℓτ|ˢ)` (feeds the tail integral,
  M011.c).  The split is used rather than a single drift bound precisely because on
  `t ≥ 2τ` the drift is dominated by `|k|t` only when `|k| ≥ |ℓ|`; when `|k| < |ℓ|`
  the `k`-decay `|k−ℓ| ≥ |ℓ|−|k| > 0` is what makes the `k`-sum converge.

* **The affine-speed drift lower bound (G1).**  The reverse-triangle bound
  `rmag_modeVel_sub_ge` gives, without any sign hypothesis on the offset,
  `|kt − ℓτ| ≥ t·|k| − τ·|ℓ|`: an affine-in-`t` lower bound with slope exactly the
  speed `σ_k = |k|`.  This is the change-of-variables spine of M011.c
  (`v = t·|k| − τ·|ℓ|`, `dv = |k| dt`).  The `drift_triangle_lower` variant
  `|kt − ℓτ| ≥ (t−τ)|k| − τ|k−ℓ|` is also re-exposed on the far-tail domain for the
  `|k−ℓ|`-offset form.

No far-tail *integration* happens here; these are the deterministic geometric
inputs. -/

/-- **`lemma_004` for the column (exp split, G2 — load-bearing).**  For `0 ≤ s`
and `0 ≤ β`, the Gevrey factor at the *joint* mixed bracket splits into the product
of a `t`-independent `k`-decay factor and a `t`-decay drift factor:
`exp(-β·⟨k−ℓ, kt−ℓτ⟩ˢ) ≤ exp(-(β/2)|k−ℓ|ˢ)·exp(-(β/2)|kt−ℓτ|ˢ)`.
Immediate from `half_add_rpow_le_mixedBracket_rpow` (`½(|m|ˢ+|η|ˢ) ≤ ⟨m,η⟩ˢ`) run
through the (monotone) exponential; the arguments match the `echoColMajorant`
Gevrey factor verbatim, so M011.d instantiates `β := c·λ_∞`. -/
theorem echo_col_exp_split {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) (t τ : ℝ) (k ℓ : Lat d) :
    Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
      ≤ Real.exp (-(β / 2) * latMag (k.val - ℓ.val) ^ s)
        * Real.exp (-(β / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsplit := half_add_rpow_le_mixedBracket_rpow hs (k.val - ℓ.val)
    (modeVel t k - modeVel τ ℓ)
  nlinarith [mul_nonneg hβ (sub_nonneg.mpr hsplit)]

/-- **`lemma_003` reverse-triangle drift lower bound (G1, affine speed `|k|`).**
For `0 ≤ t`, `0 ≤ τ`, the drift is bounded below by the affine-in-`t` function of
slope the speed `|k|`: `t·|k| − τ·|ℓ| ≤ |kt − ℓτ|`.  This is `rmag_modeVel_sub_ge`
composed with `le_abs_self`; it is the change-of-variables spine consumed by the
M011.c tail integral (substituting against the affine lower bound
`v = t·|k| − τ·|ℓ|`). -/
theorem echo_col_drift_reverse (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (k ℓ : Lat d) :
    t * rmag (kvec k) - τ * rmag (kvec ℓ) ≤ rmag (modeVel t k - modeVel τ ℓ) :=
  le_trans (le_abs_self _) (rmag_modeVel_sub_ge t τ ht hτ k ℓ)

/-- **`lemma_003` far-tail drift lower bound (G1, `|k−ℓ|`-offset form).**  The
`drift_triangle_lower` bound `(t−τ)|k| ≤ |kt−ℓτ| + τ|k−ℓ|` re-exposed on the
column far tail `2τ ≤ t` (only `τ ≤ t` is used): `(t−τ)·|k| − τ·|k−ℓ| ≤ |kt − ℓτ|`.
Complements `echo_col_drift_reverse`; the `|k−ℓ|` offset pairs with the split's
`k`-decay factor. -/
theorem echo_col_drift_lower_far (t τ : ℝ) (hτ0 : 0 ≤ τ) (hτt : 2 * τ ≤ t)
    (k ℓ : Lat d) :
    (t - τ) * rmag (kvec k) - τ * rmag (kvec k - kvec ℓ)
      ≤ rmag (modeVel t k - modeVel τ ℓ) := by
  have hle : τ ≤ t := by linarith
  have h := drift_triangle_lower t τ hτ0 hle k ℓ
  linarith

/-- **`lemma_003` resonant drift-wing lower bound (M005.h).**  For `0 ≤ t`,
`0 ≤ τ` (in particular on the resonant window `[τ,2τ]`), the drift is bounded
below by the affine "wing" around the resonance dip `t₀ = τ|ℓ|/|k|`:
`|k|·|t − t₀| ≤ |kt − ℓτ|`.  Both wings (`t ≷ t₀`) are captured at once by the
absolute value.  Route: the reverse-triangle bound `rmag_modeVel_sub_ge`
(`|t|k| − τ|ℓ|| ≤ |kt − ℓτ|`) rewritten through the dip identity
`|k|·(t − t₀) = t|k| − τ|ℓ|` (valid since `|k| ≥ 1 > 0`, `one_le_rmag_kvec`).  This
is the bounded-window analog of the far-tail `echo_col_drift_lower_far` and the
change-of-variables spine consumed by the far-from-dip drift integral in `M005.i`
(after which `|k| ≥ 1` may be dropped to feed the translation-invariant Gevrey
profile, exactly as in the far-tail sibling `echoColMajorantG_tail_integral_bound`). -/
theorem resCol_drift_wing_ge (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (k ℓ : Lat d) :
    rmag (kvec k) * |t - τ * rmag (kvec ℓ) / rmag (kvec k)|
      ≤ rmag (modeVel t k - modeVel τ ℓ) := by
  have ha1 : (1 : ℝ) ≤ rmag (kvec k) := one_le_rmag_kvec k
  have ha0 : (0 : ℝ) < rmag (kvec k) := lt_of_lt_of_le one_pos ha1
  have hrev := rmag_modeVel_sub_ge t τ ht hτ k ℓ
  have hid : rmag (kvec k) * (t - τ * rmag (kvec ℓ) / rmag (kvec k))
      = t * rmag (kvec k) - τ * rmag (kvec ℓ) := by
    field_simp
  rw [← hid, abs_mul, abs_of_pos ha0] at hrev
  exact hrev

/-! ### Gram-determinant geometry + affine master identity (M005.l)

The full-velocity column crux route needs the *perpendicular* content of the
drift `kt − ℓτ`, not just its projection onto `k`.  The single keystone is the
**affine master identity**

`|k|²·|kt − ℓτ|² = (|k|²·t − τ⟨k,ℓ⟩)² + τ²·gramDet k ℓ`,

where `gramDet k ℓ = |k|²|ℓ|² − ⟨k,ℓ⟩²` is the squared perpendicular area
(`= |k|²·|ℓ_⊥|²`).  From it follow **both** branches used downstream:

* the **perpendicular floor** `|k|²·|kt − ℓτ|² ≥ τ²·gramDet k ℓ` (drop the
  square), exposing the `τ²·|ℓ_⊥|²` the discarded wing bound could not see
  (M005.m non-parallel branch); and
* the **exact parallel reduction** on `gramDet k ℓ = 0`, where the drift
  collapses to `|k|·|t − t₁|` with the affine minimizer
  `t₁ = τ⟨k,ℓ⟩/|k|²` (M005.n parallel branch, where the landed
  `resCol_drift_wing_ge` applies as an equality).

Because `gramDet` is the cast of a *nonnegative integer*
`(∑kᵢ²)(∑ℓᵢ²) − (∑kᵢℓᵢ)²`, it is either `0` or `≥ 1`, so the `ℓ∥k` / `ℓ∦k`
case split is the decidable `by_cases gramDet k ℓ = 0` — no
linear-independence predicate needed. -/

/-- `rmag v ² = ∑ᵢ vᵢ²` (the square root undoes the square on the nonnegative
sum of squares).  Convenience unfolding used throughout the affine geometry. -/
theorem rmag_sq (v : EuclideanSpace ℝ (Fin d)) : rmag v ^ 2 = ∑ i, (v i) ^ 2 := by
  rw [rmag, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Gram determinant / squared perpendicular area (M005.l).**
`gramDet k ℓ = |k|²·|ℓ|² − ⟨k,ℓ⟩² = |k|²·|ℓ_⊥|²`. -/
noncomputable def gramDet (k ℓ : Lat d) : ℝ :=
  rmag (kvec k) ^ 2 * rmag (kvec ℓ) ^ 2 - (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ)) ^ 2

/-- `gramDet` is nonnegative — the Cauchy–Schwarz inequality for finite sums
(`Finset.sum_mul_sq_le_sq_mul_sq`: `⟨k,ℓ⟩² ≤ |k|²|ℓ|²`). -/
theorem gramDet_nonneg (k ℓ : Lat d) : 0 ≤ gramDet k ℓ := by
  unfold gramDet
  rw [rmag_sq (kvec k), rmag_sq (kvec ℓ)]
  simp only [kvec, CylinderFourier.latticeToEuclidean_apply]
  exact sub_nonneg.mpr (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (k.val i : ℝ)) (fun i => (ℓ.val i : ℝ)))

/-- **Integrality dichotomy (M005.l).**  `gramDet` equals the cast of the
integer `(∑kᵢ²)(∑ℓᵢ²) − (∑kᵢℓᵢ)²`, so being a nonnegative integer it is either
`0` or `≥ 1`.  This turns the `ℓ∥k` / `ℓ∦k` case split into a decidable
`by_cases gramDet k ℓ = 0`. -/
theorem gramDet_int_dichotomy (k ℓ : Lat d) : gramDet k ℓ = 0 ∨ 1 ≤ gramDet k ℓ := by
  set n : ℤ := (∑ i, (k.val i) ^ 2) * (∑ i, (ℓ.val i) ^ 2)
      - (∑ i, k.val i * ℓ.val i) ^ 2 with hn
  have hcast : gramDet k ℓ = (n : ℝ) := by
    unfold gramDet
    rw [rmag_sq (kvec k), rmag_sq (kvec ℓ)]
    simp only [kvec, CylinderFourier.latticeToEuclidean_apply]
    rw [hn]; push_cast; ring
  have hnn : 0 ≤ gramDet k ℓ := gramDet_nonneg k ℓ
  rw [hcast] at hnn
  have hn0 : 0 ≤ n := by exact_mod_cast hnn
  rcases eq_or_lt_of_le hn0 with h | h
  · left; rw [hcast, ← h]; norm_num
  · right; rw [hcast]
    have h1 : (1 : ℤ) ≤ n := by omega
    exact_mod_cast h1

/-- **Affine master identity (M005.l, keystone).**
`|k|²·|kt − ℓτ|² = (|k|²·t − τ⟨k,ℓ⟩)² + τ²·gramDet k ℓ`.  Both sides are the
same degree-2 polynomial in `t`, `τ` and the coordinates `kᵢ`, `ℓᵢ`; expand
`|·|² = ∑(·)²`, `modeVel = t•kvec / τ•kvec`, and collect. -/
theorem mixedNorm_sq_affine (t τ : ℝ) (k ℓ : Lat d) :
    rmag (kvec k) ^ 2 * rmag (modeVel t k - modeVel τ ℓ) ^ 2
      = (rmag (kvec k) ^ 2 * t - τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ))) ^ 2
        + τ ^ 2 * gramDet k ℓ := by
  have hAk : rmag (kvec k) ^ 2 = ∑ i, (k.val i : ℝ) ^ 2 := by
    rw [rmag_sq]; simp only [kvec, CylinderFourier.latticeToEuclidean_apply]
  have hBl : rmag (kvec ℓ) ^ 2 = ∑ i, (ℓ.val i : ℝ) ^ 2 := by
    rw [rmag_sq]; simp only [kvec, CylinderFourier.latticeToEuclidean_apply]
  have hD : rmag (modeVel t k - modeVel τ ℓ) ^ 2
      = ∑ i, (t * (k.val i : ℝ) - τ * (ℓ.val i : ℝ)) ^ 2 := by
    rw [rmag_sq]; apply Finset.sum_congr rfl; intro i _
    simp only [modeVel, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, latticeToEuclidean_apply, smul_eq_mul]
  have hexp : (∑ i, (t * (k.val i : ℝ) - τ * (ℓ.val i : ℝ)) ^ 2)
      = t ^ 2 * (∑ i, (k.val i : ℝ) ^ 2)
        - 2 * t * τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ))
        + τ ^ 2 * (∑ i, (ℓ.val i : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  unfold gramDet
  rw [hAk, hBl, hD, hexp]
  ring

/-- **Perpendicular floor (M005.l).**  Dropping the affine square term in the
master identity: `τ²·gramDet k ℓ ≤ |k|²·|kt − ℓτ|²`.  This is the drift lower
bound that exposes the perpendicular velocity content `τ²·|ℓ_⊥|²`. -/
theorem resCol_mixedNorm_sq_perp_floor (t τ : ℝ) (k ℓ : Lat d) :
    τ ^ 2 * gramDet k ℓ ≤ rmag (kvec k) ^ 2 * rmag (modeVel t k - modeVel τ ℓ) ^ 2 := by
  rw [mixedNorm_sq_affine]
  nlinarith [sq_nonneg (rmag (kvec k) ^ 2 * t - τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ)))]

/-- **Exact parallel reduction (M005.l).**  When `gramDet k ℓ = 0` (the `ℓ∥k`
case) the master identity collapses to `|k|²·|kt − ℓτ|² = (|k|²·t − τ⟨k,ℓ⟩)²`,
whence the drift is exactly the affine wing about the minimizer
`t₁ = τ⟨k,ℓ⟩/|k|²`:
`|kt − ℓτ| = |k|·|t − τ⟨k,ℓ⟩/|k|²|`.  Both sides are nonnegative and their
squares agree, so `Real.sqrt_sq` closes it (uses `|k| ≥ 1 > 0`). -/
theorem resCol_parallel_reduction (t τ : ℝ) (k ℓ : Lat d)
    (hg : gramDet k ℓ = 0) :
    rmag (modeVel t k - modeVel τ ℓ)
      = rmag (kvec k)
          * |t - τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ)) / rmag (kvec k) ^ 2| := by
  have hA1 : (1 : ℝ) ≤ rmag (kvec k) := one_le_rmag_kvec k
  have hA0 : (0 : ℝ) < rmag (kvec k) := lt_of_lt_of_le one_pos hA1
  have hr2 : rmag (kvec k) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hA0)
  have key := mixedNorm_sq_affine t τ k ℓ
  rw [hg, mul_zero, add_zero] at key
  have hρ0 : 0 ≤ rmag (modeVel t k - modeVel τ ℓ) := rmag_nonneg _
  have hR0 : 0 ≤ rmag (kvec k)
      * |t - τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ)) / rmag (kvec k) ^ 2| :=
    mul_nonneg (le_of_lt hA0) (abs_nonneg _)
  have hgoalsq : rmag (modeVel t k - modeVel τ ℓ) ^ 2
      = (rmag (kvec k)
          * |t - τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ)) / rmag (kvec k) ^ 2|) ^ 2 := by
    rw [mul_pow, sq_abs]
    apply mul_left_cancel₀ hr2
    rw [key]
    field_simp
  calc rmag (modeVel t k - modeVel τ ℓ)
      = Real.sqrt (rmag (modeVel t k - modeVel τ ℓ) ^ 2) := (Real.sqrt_sq hρ0).symm
    _ = Real.sqrt ((rmag (kvec k)
          * |t - τ * (∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ)) / rmag (kvec k) ^ 2|) ^ 2) := by
        rw [hgoalsq]
    _ = _ := Real.sqrt_sq hR0

end LandauDamping.Echo
