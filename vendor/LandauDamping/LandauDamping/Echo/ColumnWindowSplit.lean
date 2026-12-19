import LandauDamping.Echo.ColumnResonant

/-!
# Column resonant core and window split (items 11c, 11d)

The column resonant core, the off-resonant sets in `t`, the window split, and the
resonant-window deliverable `res_col_bound` (over `t ∈ [τ,2τ]`).

Note `echo_col_bound`, the far-tail (`t ≥ 2τ`) deliverable, is **not** here — it lives in
`LandauDamping.Echo.WindowIntegral`. The split blurb this header was written from named
both; that was a Stage-1 slip, corrected on migration.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

As in `Echo/ColumnResonant.lean`, brackets carry the velocity-frequency slot in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`.  Statements are verbatim modulo that re-typing; the only
touched proof steps are

* the ascription of the drift vector `W = kt − ℓτ` (`Fin d → ℝ` ↦ `EuclideanSpace ℝ (Fin d)`);
* the amplitude-floor step `A₀ ≤ ⟨k, kt⟩` inside `col_echo_core_le`, where the source's
  `sqrt_etaFreqSq_le_mixedBracket` + `rmag_modeVel` pair is replaced by
  `CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine` — this is the module's **only**
  on-line bracket (`⟨k, kt⟩ = mixedBracket k (t • latticeToEuclidean k)` by `rfl`); everywhere
  else the estimated bracket is the drift bracket `⟨k−ℓ, kt−ℓτ⟩`, to which no `FrequencyLine`
  lemma applies; and
* the single-coordinate bound `|k_{j⋆}| ≤ |k|`, which the source read off the coordinate sum
  under `rmag` and which now goes through `rmag_sq` plus `Finset.single_le_sum`.

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/ColumnWindowSplit.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### Column resonant core / off-resonant sets (in `t`) and window split (item 11c/11d). -/

/-- Column resonant core (in `t`): `|kt − ℓτ| < (1/100)|ℓ|τ`. -/
def Rescol (τ : ℝ) (k ℓ : Lat d) : Set ℝ :=
  {t | rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec ℓ) * τ}

/-- Column off-resonant set (in `t`): `(1/100)|ℓ|τ ≤ |kt − ℓτ|`. -/
def RegionOcol (τ : ℝ) (k ℓ : Lat d) : Set ℝ :=
  {t | (1 / 100) * rmag (kvec ℓ) * τ ≤ rmag (modeVel t k - modeVel τ ℓ)}

theorem measurableSet_Rescol (τ : ℝ) (k ℓ : Lat d) : MeasurableSet (Rescol τ k ℓ) :=
  measurableSet_lt ((continuous_rmag.comp
    ((continuous_modeVel k).sub continuous_const)).measurable) measurable_const

theorem measurableSet_RegionOcol (τ : ℝ) (k ℓ : Lat d) : MeasurableSet (RegionOcol τ k ℓ) :=
  measurableSet_le measurable_const ((continuous_rmag.comp
    ((continuous_modeVel k).sub continuous_const)).measurable)

/-- **(11d support) Column window split:** `[τ,2τ] = ([τ,2τ]∩Rescol) ∪ ([τ,2τ]∩RegionOcol)`. -/
theorem col_window_split (τ : ℝ) (k ℓ : Lat d) :
    Set.Icc τ (2 * τ)
      = (Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ) ∪ (Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ) := by
  rw [← Set.inter_union_distrib_left]
  have hcover : Rescol τ k ℓ ∪ RegionOcol τ k ℓ = Set.univ := by
    ext t
    simp only [Rescol, RegionOcol, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact lt_or_ge _ _
  rw [hcover, Set.inter_univ]

set_option maxHeartbeats 1200000 in
/-- **(11c deliverable) Column resonant-core bound** (transpose of `echo_row_core_le`).
For `τ ≥ 1`, the `k`-sum of the core masses over `[τ,2τ]∩Rescol` is bounded by the
absolute constant `2^b·C_⋆^col·d·(S₁(c·λ_∞/4d))^d`.  Comparability (11a) supplies the
`σ ≍ κ` facts (`κ = |ℓ|`) and the amplitude floor `⟨k,kt⟩ ≥ (99/200)|ℓ|τ`. -/
theorem col_echo_core_le (P : LDParameters d) {s c τ : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) (hτ : 1 ≤ τ) (ℓ : Lat d) :
    (∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c * (d : ℝ)
          * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hs0 : 0 < s := by linarith
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  have hτpos : (0 : ℝ) < τ := by linarith
  have hβpos : 0 < c * P.lamInf := mul_pos hc hlamInf
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsqrtd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hℓpos_rmag : 0 < rmag (kvec ℓ) := lt_of_lt_of_le one_pos (one_le_rmag_kvec ℓ)
  have hα : 0 ≤ echoAlpha s P.a := le_of_lt (lt_trans zero_lt_one (one_lt_echoAlpha P.ha_lo hs1 ha'))
  have hinj : Function.Injective (fun k : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h2 : a.val i - ℓ.val i = b.val i - ℓ.val i := by
      have := congrFun hab i; simpa only [Pi.sub_apply] using this
    omega
  have hperk : ∀ k : Lat d,
      (∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ∑ j : Fin d, ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
            * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))) := by
    intro k
    by_cases hres : ∃ t ∈ Set.Icc τ (2 * τ),
        rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec ℓ) * τ
    · obtain ⟨jstar, hjstar⟩ := col_exists_coord_ge_of_resonant hd τ hτpos k ℓ hres
      obtain ⟨hlow, hhigh⟩ := col_amplitude_comparability τ hτpos k ℓ hres
      have hkpos : 0 < rmag (kvec k) := lt_of_lt_of_le one_pos (one_le_rmag_kvec k)
      have hcoordle : |(k.val jstar : ℝ)| ≤ rmag (kvec k) := by
        -- a single coordinate square is at most the full sum of squares `rmag (kvec k) ^ 2`
        have hentry : (kvec k) jstar = (k.val jstar : ℝ) := by
          simp only [kvec, CylinderFourier.latticeToEuclidean_apply]
        have hsq : (k.val jstar : ℝ) ^ 2 ≤ rmag (kvec k) ^ 2 := by
          rw [rmag_sq, ← hentry]
          exact Finset.single_le_sum (f := fun i => (kvec k i) ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ jstar)
        nlinarith [hsq, sq_abs ((k.val jstar : ℝ)), abs_nonneg ((k.val jstar : ℝ)),
          rmag_nonneg (kvec k)]
      have hσpos' : 0 < |(k.val jstar : ℝ)| :=
        lt_of_lt_of_le (div_pos hℓpos_rmag (mul_pos (by norm_num) hsqrtd)) hjstar
      have hσ_ub : |(k.val jstar : ℝ)| ≤ (101 / 100) * rmag (kvec ℓ) := le_trans hcoordle hhigh
      have hamp' : 0 ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) hℓpos_rmag.le
      have hratio' : rmag (kvec k) / rmag (kvec ℓ) ≤ 100 / 99 := by
        rw [div_le_iff₀ hℓpos_rmag]; nlinarith [hhigh, hℓpos_rmag]
      -- amplitude floor `A₀ = (99/200)|ℓ|τ ≤ ⟨k,kt⟩` on the whole window (uses comparability)
      set A₀ : ℝ := (99 / 200) * rmag (kvec ℓ) * τ with hA₀def
      have hA₀nn : 0 ≤ A₀ := by rw [hA₀def]; positivity
      have hn' : |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| = 0 ∨
          1 ≤ |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| := by
        rcases eq_or_ne (k.val jstar) (ℓ.val jstar) with h | h
        · left; rw [h]; simp
        · right
          have hz : 1 ≤ |k.val jstar - ℓ.val jstar| := Int.one_le_abs (sub_ne_zero.mpr h)
          calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
            _ ≤ ((|k.val jstar - ℓ.val jstar| : ℤ) : ℝ) := by exact_mod_cast hz
            _ = |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| := by rw [Int.cast_abs, Int.cast_sub]
      have hSEB := col_scalar_echo_bound (d := d) hd P (s := s) (a := P.a) (c := c) (τ := τ)
        (κ := rmag (kvec ℓ)) (σ := |(k.val jstar : ℝ)|)
        (kj := (k.val jstar : ℝ)) (ℓj := (ℓ.val jstar : ℝ)) (A := A₀)
        (ratioAmp := rmag (kvec k) / rmag (kvec ℓ))
        (n := |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)|)
        hs hs1 P.ha_lo ha' hc hτ (one_le_rmag_kvec ℓ) hjstar hσ_ub hσpos' hamp' hratio'
        (by rw [hA₀def]) rfl (abs_nonneg _) rfl rfl hn'
      set SPEC : ℝ := ∏ i ∈ Finset.univ.erase jstar,
          Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s) with hSPECdef
      have hSPECnn : 0 ≤ SPEC := Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
      have hSmeas : MeasurableSet (Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ) :=
        measurableSet_Icc.inter (measurableSet_Rescol τ k ℓ)
      have hSsub : Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ ⊆ Set.Icc τ (2 * τ) := Set.inter_subset_left
      -- pointwise: `resColMajorantG ≤ (2^b·SPEC)·echoColScalarG(A₀)` on `[τ,2τ]`
      have hptwise : ∀ t ∈ Set.Icc τ (2 * τ), resColMajorantG P s c τ ℓ k t
          ≤ (2 ^ P.b * SPEC) * echoColScalarG P s c τ (rmag (kvec k) / rmag (kvec ℓ))
              (k.val jstar : ℝ) (ℓ.val jstar : ℝ) A₀ t := by
        intro t ht
        obtain ⟨htlo, hthi⟩ := ht
        have htmτ : 0 ≤ t - τ := by linarith
        -- amplitude floor at this `t`
        have hAfloor : A₀ ≤ mixedBracket k.val (modeVel t k) := by
          -- on-line bracket: `FrequencyLine.mul_latticeNorm_le_mixedBracket_onLine`
          have h1 : t * rmag (kvec k) ≤ mixedBracket k.val (modeVel t k) := by
            rw [rmag_kvec_eq_latMag]
            exact CylinderFourier.mul_latticeNorm_le_mixedBracket_onLine t k.val
          have h2 : (99 / 200) * rmag (kvec ℓ) ≤ rmag (kvec k) := hlow
          have h3 : (99 / 200) * rmag (kvec ℓ) * τ ≤ t * rmag (kvec k) := by
            calc (99 / 200) * rmag (kvec ℓ) * τ ≤ rmag (kvec k) * τ := by nlinarith [hlow, hτ0]
              _ ≤ rmag (kvec k) * t := by nlinarith [hkpos.le, htlo]
              _ = t * rmag (kvec k) := by ring
          rw [hA₀def]; linarith [h1, h3]
        -- gain reduction: `λ(t) − λ(τ) ≤ 0`
        have hgapraw := lam_sub_ge_timegap_quarter P (by linarith : (1:ℝ) ≤ t) hτ0 htlo
        have hgapnn : 0 ≤ (P.a * P.delta / 4) * (t - τ) / (jbr τ ^ P.a * jbr t) := by
          have h1 : 0 ≤ (P.a * P.delta / 4) * (t - τ) :=
            mul_nonneg (div_nonneg (mul_nonneg P.ha_lo.le P.hdelta.le) (by norm_num)) htmτ
          have h2 : 0 < jbr τ ^ P.a * jbr t :=
            mul_pos (Real.rpow_pos_of_pos (jbr_pos τ) _) (jbr_pos t)
          exact div_nonneg h1 h2.le
        have hlamle : lam P t - lam P τ ≤ 0 := by linarith [le_trans hgapnn hgapraw]
        have hgainred : Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
            ≤ Real.exp ((lam P t - lam P τ) * A₀ ^ s) := by
          apply Real.exp_le_exp.mpr
          have hAs : A₀ ^ s ≤ mixedBracket k.val (modeVel t k) ^ s :=
            Real.rpow_le_rpow hA₀nn hAfloor hs0.le
          nlinarith [hAs, hlamle, Real.rpow_nonneg hA₀nn s]
        -- coordinate split of the drift decay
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
              * coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) ^ s)) ≤ SPEC := by
          rw [hSPECdef]
          apply Finset.prod_le_prod₀
          · intro i _; exact (Real.exp_pos _).le
          · intro i _
            apply Real.exp_le_exp.mpr
            have hcb : |((k.val - ℓ.val) i : ℝ)|
                ≤ coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) := by
              rw [coordBracket, ← Real.sqrt_sq_eq_abs]
              apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg ((modeVel t k - modeVel τ ℓ) i)]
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
                  * coordBracket ((k.val - ℓ.val) j : ℝ) ((modeVel t k - modeVel τ ℓ) j) ^ s) := hsplit
            _ = Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val - ℓ.val) jstar : ℝ) ((modeVel t k - modeVel τ ℓ) jstar) ^ s)
                * ∏ i ∈ Finset.univ.erase jstar, Real.exp (-(c * P.lamInf / (d : ℝ))
                    * coordBracket ((k.val - ℓ.val) i : ℝ) ((modeVel t k - modeVel τ ℓ) i) ^ s) :=
                hprodsplit
            _ ≤ Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val - ℓ.val) jstar : ℝ) ((modeVel t k - modeVel τ ℓ) jstar) ^ s)
                * SPEC := mul_le_mul_of_nonneg_left hspec_le (Real.exp_pos _).le
            _ = SPEC * Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                      ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s) := by rw [hact]; ring
        have hfacnn : 0 ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
            * Real.exp ((lam P t - lam P τ) * A₀ ^ s) :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (div_nonneg (rmag_nonneg _) (rmag_nonneg _))) htmτ) (Real.exp_pos _).le
        unfold resColMajorantG echoColScalarG
        calc 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp ((lam P t - lam P τ) * A₀ ^ s)
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_left hgainred
                  (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                    (div_nonneg (rmag_nonneg _) (rmag_nonneg _))) htmτ)
          _ = (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp ((lam P t - lam P τ) * A₀ ^ s))
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := by ring
          _ ≤ (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                * Real.exp ((lam P t - lam P τ) * A₀ ^ s))
              * (SPEC * Real.exp (-(c * P.lamInf / (d : ℝ))
                  * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                      ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s)) :=
              mul_le_mul_of_nonneg_left hexp_bound hfacnn
          _ = (2 ^ P.b * SPEC) * (rmag (kvec k) / rmag (kvec ℓ) * (t - τ)
                * Real.exp (-(c * P.lamInf / (d : ℝ))
                    * coordBracket ((k.val jstar : ℝ) - (ℓ.val jstar : ℝ))
                        ((k.val jstar : ℝ) * t - (ℓ.val jstar : ℝ) * τ) ^ s)
                * Real.exp ((lam P t - lam P τ) * A₀ ^ s)) := by ring
      have hbound : (∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
          ≤ ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
              * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
              * ((∏ i ∈ Finset.univ.erase jstar,
                    Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
                 * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                     * |((k.val - ℓ.val) jstar : ℝ)| ^ s))) := by
        calc (∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
            ≤ ENNReal.ofReal (∫ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ,
                resColMajorantG P s c τ ℓ k t) :=
              kernelE_setLIntegral_le_ofReal_colG P hc hτ0 k ℓ hSmeas hSsub
          _ ≤ ENNReal.ofReal (∫ t in Set.Icc τ (2 * τ), resColMajorantG P s c τ ℓ k t) := by
              apply ENNReal.ofReal_le_ofReal
              exact setIntegral_mono_set (continuous_resColMajorantG P s c τ ℓ k).integrableOn_Icc
                ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _
                  (fun t ht => resColMajorantG_nonneg P ht.1 ℓ k)))
                (Filter.EventuallySubset.of_subset hSsub)
          _ ≤ ENNReal.ofReal ((2 ^ P.b * SPEC)
                * (echoColScalarConst P s c * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
                    * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                        * |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| ^ s))) := by
              apply ENNReal.ofReal_le_ofReal
              calc ∫ t in Set.Icc τ (2 * τ), resColMajorantG P s c τ ℓ k t
                  ≤ ∫ t in Set.Icc τ (2 * τ), (2 ^ P.b * SPEC)
                      * echoColScalarG P s c τ (rmag (kvec k) / rmag (kvec ℓ))
                          (k.val jstar : ℝ) (ℓ.val jstar : ℝ) A₀ t :=
                    setIntegral_mono_on (continuous_resColMajorantG P s c τ ℓ k).integrableOn_Icc
                      ((continuous_const.mul (continuous_echoColScalarG P s c τ
                        (rmag (kvec k) / rmag (kvec ℓ)) (k.val jstar : ℝ) (ℓ.val jstar : ℝ)
                        A₀)).integrableOn_Icc)
                      measurableSet_Icc hptwise
                _ = (2 ^ P.b * SPEC)
                      * ∫ t in Set.Icc τ (2 * τ), echoColScalarG P s c τ
                          (rmag (kvec k) / rmag (kvec ℓ)) (k.val jstar : ℝ) (ℓ.val jstar : ℝ)
                          A₀ t := integral_const_mul _ _
                _ ≤ (2 ^ P.b * SPEC)
                      * (echoColScalarConst P s c * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
                          * Real.exp (-(c * P.lamInf / (4 * (d : ℝ)))
                              * |(k.val jstar : ℝ) - (ℓ.val jstar : ℝ)| ^ s)) :=
                    mul_le_mul_of_nonneg_left hSEB (mul_nonneg (by positivity) hSPECnn)
          _ = ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
                * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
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
        (f := fun j : Fin d => ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
          * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
          * ((∏ i ∈ Finset.univ.erase j,
                Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
             * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))))
        (fun j _ => zero_le) (Finset.mem_univ jstar))
    · have hempty : Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨htI, htR⟩
        exact hres ⟨t, htI, htR⟩
      rw [hempty, MeasureTheory.Measure.restrict_empty, MeasureTheory.lintegral_zero_measure]
      exact zero_le
  have hc''pos : 0 < c * P.lamInf / (4 * (d : ℝ)) := div_pos hβpos (mul_pos (by norm_num) hdR)
  have hcc : c * P.lamInf / (4 * (d : ℝ)) ≤ c * P.lamInf / (d : ℝ) :=
    div_le_div_of_nonneg_left hβpos.le hdR (by linarith [hdR])
  have hCstar_nn : 0 ≤ 2 ^ P.b * echoColScalarConst P s c :=
    mul_nonneg (by positivity) (echoColScalarConst_nonneg P s c hα)
  calc (∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ∑' k : Lat d, ∑ j : Fin d, ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
            * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))) :=
        ENNReal.tsum_le_tsum hperk
    _ = ∑ j : Fin d, ∑' k : Lat d, ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
            * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |((k.val - ℓ.val) i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |((k.val - ℓ.val) j : ℝ)| ^ s))) :=
        Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
    _ ≤ ∑ j : Fin d, ∑' m : LatticeVec d, ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
            * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |(m i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |(m j : ℝ)| ^ s))) := by
        apply Finset.sum_le_sum
        intro j _
        exact ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun m => ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c
            * rmag (kvec ℓ) ^ ((1 - s) * echoAlpha s P.a - 2)
            * ((∏ i ∈ Finset.univ.erase j,
                  Real.exp (-(c * P.lamInf / (d : ℝ)) * |(m i : ℝ)| ^ s))
               * Real.exp (-(c * P.lamInf / (4 * (d : ℝ))) * |(m j : ℝ)| ^ s))))
    _ ≤ ENNReal.ofReal (2 ^ P.b * echoColScalarConst P s c * (d : ℝ)
          * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d) :=
        echo_core_bound hs0 hs1 P.ha_lo ha' hc''pos hcc hCstar_nn (one_le_rmag_kvec ℓ)

/-- **(11d support) Column region-O per-mode bound** (transpose of
`echo_bound_regionO_permode`).  On `S ⊆ [τ,2τ]` with off-resonant condition
`(1/100)|ℓ|τ ≤ |kt−ℓτ|`, the per-mode drift integral is `≤ (C/2)·(|m|+1)·e^{−(β/2)|m|ˢ}`
(`m = k−ℓ`).  The `|k|/|ℓ| ≤ |m|+1` factor forces the first-moment lattice sum. -/
theorem echo_col_bound_regionO_permode {β s τ : ℝ} (hβ : 0 < β) (hs : 0 < s) (hτ : 1 ≤ τ)
    {C : ℝ} (hC : ∀ y : ℝ, 1 ≤ y → y ^ 2 * Real.exp (-(β / 2) * (y / 100) ^ s) ≤ C)
    (k ℓ : Lat d) (hk : 1 ≤ rmag (kvec k)) (hℓ : 1 ≤ rmag (kvec ℓ))
    {S : Set ℝ} (hSmeas : MeasurableSet S) (hSsub : S ⊆ Set.Icc τ (2 * τ))
    (hO : ∀ t ∈ S, (1 / 100) * rmag (kvec ℓ) * τ ≤ rmag (modeVel t k - modeVel τ ℓ)) :
    (∫ t in S, (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s))
      ≤ (C / 2) * (latMag (k.val - ℓ.val) + 1)
          * Real.exp (-(β / 2) * latMag (k.val - ℓ.val) ^ s) := by
  set K : ℝ := rmag (kvec k) with hK
  set L : ℝ := rmag (kvec ℓ) with hL
  set m : LatticeVec d := k.val - ℓ.val with hm
  have hK0 : 0 ≤ K := rmag_nonneg _
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hℓ
  have hτpos : 0 < τ := lt_of_lt_of_le one_pos hτ
  have hlm0 : 0 ≤ latMag m := latMag_nonneg _
  -- `|k|/|ℓ| ≤ |m| + 1`
  have hratio : K / L ≤ latMag m + 1 := by
    have htri : K ≤ latMag m + L := by
      rw [hK, hL, hm, latMag_sub_eq_rmag_kvec_sub]
      calc rmag (kvec k) = rmag (kvec k - kvec ℓ + kvec ℓ) := by rw [sub_add_cancel]
        _ ≤ rmag (kvec k - kvec ℓ) + rmag (kvec ℓ) := rmag_add_le _ _
    rw [div_le_iff₀ hLpos]
    nlinarith [htri, hℓ, hlm0, mul_nonneg hlm0 (by linarith [hℓ] : (0:ℝ) ≤ L - 1)]
  set D0 : ℝ := (latMag m + 1) * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s)
      * Real.exp (-(β / 2) * latMag m ^ s) with hD0
  have hD0nn : 0 ≤ D0 := by rw [hD0]; positivity
  have hWcont : Continuous (fun t : ℝ => (modeVel t k - modeVel τ ℓ : EuclideanSpace ℝ (Fin d))) :=
    (continuous_modeVel k).sub continuous_const
  have hfcont : Continuous (fun t : ℝ => (K / L) * (t - τ)
      * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul
      ((continuous_const.mul (((continuous_mixedBracket_snd (k.val - ℓ.val)).comp
        hWcont).rpow_const (fun t => Or.inl (mixedBracket_pos _ _).ne'))).rexp))
  have hgcont : Continuous (fun t : ℝ => D0 * (t - τ)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hfInt : IntegrableOn (fun t : ℝ => (K / L) * (t - τ)
      * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) S :=
    (hfcont.continuousOn.integrableOn_Icc).mono_set hSsub
  have hgInt : IntegrableOn (fun t : ℝ => D0 * (t - τ)) S :=
    (hgcont.continuousOn.integrableOn_Icc).mono_set hSsub
  have hpt : ∀ t ∈ S, (K / L) * (t - τ)
        * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
      ≤ D0 * (t - τ) := by
    intro t htS
    obtain ⟨htlo, hthi⟩ := hSsub htS
    have hd0 : (0 : ℝ) ≤ t - τ := by linarith
    set W : EuclideanSpace ℝ (Fin d) := modeVel t k - modeVel τ ℓ with hW
    have hsplit : (1 / 2) * (latMag m ^ s + rmag W ^ s) ≤ mixedBracket m W ^ s :=
      half_add_rpow_le_mixedBracket_rpow hs.le m W
    have hexpsplit : Real.exp (-β * mixedBracket m W ^ s)
        ≤ Real.exp (-(β / 2) * latMag m ^ s) * Real.exp (-(β / 2) * rmag W ^ s) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hsplit, hβ.le]
    have hWlow : (1 / 100) * L * τ ≤ rmag W := hO t htS
    have hWlow0 : (0 : ℝ) ≤ (1 / 100) * L * τ := by positivity
    have hWrpow : ((1 / 100) * L * τ) ^ s ≤ rmag W ^ s := Real.rpow_le_rpow hWlow0 hWlow hs.le
    have hexpW : Real.exp (-(β / 2) * rmag W ^ s)
        ≤ Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s) := by
      apply Real.exp_le_exp.mpr; nlinarith [hWrpow, hβ.le]
    have hexpnn1 : 0 ≤ Real.exp (-(β / 2) * latMag m ^ s) := (Real.exp_pos _).le
    have hexpnn2 : 0 ≤ Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s) := (Real.exp_pos _).le
    have hfac1 : Real.exp (-β * mixedBracket m W ^ s)
        ≤ Real.exp (-(β / 2) * latMag m ^ s) * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s) :=
      le_trans hexpsplit (mul_le_mul_of_nonneg_left hexpW hexpnn1)
    have hcoef : (K / L) * (t - τ) ≤ (latMag m + 1) * (t - τ) :=
      mul_le_mul_of_nonneg_right hratio hd0
    calc (K / L) * (t - τ) * Real.exp (-β * mixedBracket m W ^ s)
        ≤ (K / L) * (t - τ)
            * (Real.exp (-(β / 2) * latMag m ^ s)
              * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s)) :=
          mul_le_mul_of_nonneg_left hfac1 (mul_nonneg (div_nonneg hK0 hLpos.le) hd0)
      _ ≤ (latMag m + 1) * (t - τ)
            * (Real.exp (-(β / 2) * latMag m ^ s)
              * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s)) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hexpnn1 hexpnn2)
      _ = D0 * (t - τ) := by rw [hD0]; ring
  have hInt_Icc : (∫ t in Set.Icc τ (2 * τ), (t - τ)) = τ ^ 2 / 2 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : τ ≤ 2 * τ),
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hInt_S_nonneg : (∫ t in S, (t - τ)) ≤ τ ^ 2 / 2 := by
    rw [← hInt_Icc]
    refine setIntegral_mono_set
      (continuous_id.sub continuous_const).continuousOn.integrableOn_Icc ?_ (Filter.EventuallySubset.of_subset hSsub)
    exact (ae_restrict_iff' measurableSet_Icc).mpr
      (ae_of_all _ fun t ht => sub_nonneg.mpr (Set.mem_Icc.mp ht).1)
  calc (∫ t in S, (K / L) * (t - τ)
        * Real.exp (-β * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s))
      ≤ ∫ t in S, D0 * (t - τ) := setIntegral_mono_on hfInt hgInt hSmeas hpt
    _ = D0 * ∫ t in S, (t - τ) := integral_const_mul D0 _
    _ ≤ D0 * (τ ^ 2 / 2) := mul_le_mul_of_nonneg_left hInt_S_nonneg hD0nn
    _ ≤ (C / 2) * (latMag m + 1) * Real.exp (-(β / 2) * latMag m ^ s) := by
        have hy : (1 : ℝ) ≤ L * τ := by nlinarith [hℓ, hτ]
        have hyeq : ((L * τ) / 100) ^ s = ((1 / 100) * L * τ) ^ s := by congr 1; ring
        have hsup : (L * τ) ^ 2 * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s) ≤ C := by
          have := hC (L * τ) hy; rwa [hyeq] at this
        have hEnn : 0 ≤ Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s) := (Real.exp_pos _).le
        have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith [hℓ]
        have hquad : τ ^ 2 ≤ (L * τ) ^ 2 := by rw [mul_pow]; nlinarith [hL2, sq_nonneg τ]
        have hstep : τ ^ 2 * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s) ≤ C :=
          le_trans (mul_le_mul_of_nonneg_right hquad hEnn) hsup
        rw [hD0]
        have hexpm : 0 ≤ Real.exp (-(β / 2) * latMag m ^ s) := (Real.exp_pos _).le
        have hPEnn : (0 : ℝ) ≤ (latMag m + 1) * Real.exp (-(β / 2) * latMag m ^ s) / 2 :=
          div_nonneg (mul_nonneg (by linarith [hlm0]) hexpm) (by norm_num)
        calc (latMag m + 1) * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s)
                * Real.exp (-(β / 2) * latMag m ^ s) * (τ ^ 2 / 2)
            = ((latMag m + 1) * Real.exp (-(β / 2) * latMag m ^ s) / 2)
                * (τ ^ 2 * Real.exp (-(β / 2) * ((1 / 100) * L * τ) ^ s)) := by ring
          _ ≤ ((latMag m + 1) * Real.exp (-(β / 2) * latMag m ^ s) / 2) * C :=
              mul_le_mul_of_nonneg_left hstep hPEnn
          _ = (C / 2) * (latMag m + 1) * Real.exp (-(β / 2) * latMag m ^ s) := by ring

set_option maxHeartbeats 800000 in
/-- **(11d deliverable) Column off-resonant bound** (transpose of `echo_row_regionO_le`,
with the first-moment `(|m|+1)` absorption of `echo_col_bound`).  For `τ ≥ 1`, the
`k`-sum of the off-resonant masses over `[τ,2τ]∩RegionOcol` is bounded by
`2^b·(C/2)·C_g·echoLatConstD(c·λ_∞/4) s`. -/
theorem col_echo_regionO_le (P : LDParameters d) {s c τ : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hs1 : s ≤ 1) (hτ : 1 ≤ τ) {C : ℝ} (hCnn : 0 ≤ C)
    (hC : ∀ y : ℝ, 1 ≤ y → y ^ 2 * Real.exp (-(c * P.lamInf / 2) * (y / 100) ^ s) ≤ C)
    {Cg : ℝ} (hCgnn : 0 ≤ Cg)
    (hCg : ∀ m : LatticeVec d, latMag m + 1
      ≤ Cg * Real.exp (c * P.lamInf / 2 / 2 * latMag m ^ s))
    (ℓ : Lat d) :
    (∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ENNReal.ofReal (2 ^ P.b * (C / 2) * Cg * echoLatConstD (d := d) (c * P.lamInf / 2 / 2) s) := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : 0 < c * P.lamInf := mul_pos hc hlamInf
  have hγ : 0 < c * P.lamInf / 2 := by linarith
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  have h2b : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
  set A2 : ℝ := 2 ^ P.b * (C / 2) with hA2
  have hA2nn : 0 ≤ A2 := by rw [hA2]; positivity
  have hCCgnn : 0 ≤ A2 * Cg := mul_nonneg hA2nn hCgnn
  have hinj : Function.Injective (fun k : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h2 : a.val i - ℓ.val i = b.val i - ℓ.val i := by
      have := congrFun hab i; simpa only [Pi.sub_apply] using this
    omega
  have hperk : ∀ k : Lat d,
      ∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (A2 * (latMag (k.val - ℓ.val) + 1)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
    intro k
    have hSmeas : MeasurableSet (Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ) :=
      measurableSet_Icc.inter (measurableSet_RegionOcol τ k ℓ)
    have hSsub : Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ ⊆ Set.Icc τ (2 * τ) := Set.inter_subset_left
    have hpermcont : Continuous (fun t : ℝ => (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
        * Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).mul
        ((continuous_const.mul (((continuous_mixedBracket_snd (k.val - ℓ.val)).comp
          ((continuous_modeVel k).sub continuous_const)).rpow_const
            (fun t => Or.inl (mixedBracket_pos _ _).ne'))).rexp))
    have hpt : ∀ t ∈ Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, resColMajorantG P s c τ ℓ k t
        ≤ 2 ^ P.b * ((rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
            * Real.exp (-(c * P.lamInf)
                * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) := by
      intro t ht
      obtain ⟨htlo, hthi⟩ := hSsub ht
      have hgain : Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) ≤ 1 :=
        gain_le_one P s t τ (mixedBracket k.val (modeVel t k)) (by linarith) hτ0 htlo
          (mixedBracket_nonneg _ _)
      have hbase_nn : 0 ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
          * Real.exp (-(c * P.lamInf)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (div_nonneg (rmag_nonneg _) (rmag_nonneg _))) (by linarith)) (Real.exp_pos _).le
      unfold resColMajorantG
      calc 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          = (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s))
            * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) := by ring
        _ ≤ (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) * 1 :=
            mul_le_mul_of_nonneg_left hgain hbase_nn
        _ = 2 ^ P.b * ((rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) := by ring
    calc ∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, kernelE (Sch P s c) t τ k ℓ
        ≤ ENNReal.ofReal (∫ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ,
            resColMajorantG P s c τ ℓ k t) :=
          kernelE_setLIntegral_le_ofReal_colG P hc hτ0 k ℓ hSmeas hSsub
      _ ≤ ENNReal.ofReal (A2 * (latMag (k.val - ℓ.val) + 1)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
          apply ENNReal.ofReal_le_ofReal
          calc ∫ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, resColMajorantG P s c τ ℓ k t
              ≤ ∫ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, 2 ^ P.b
                  * ((rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                    * Real.exp (-(c * P.lamInf)
                        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) := by
                apply setIntegral_mono_on
                · exact ((continuous_resColMajorantG P s c τ ℓ k).integrableOn_Icc).mono_set hSsub
                · exact ((continuous_const.mul hpermcont).integrableOn_Icc).mono_set hSsub
                · exact hSmeas
                · exact hpt
            _ = 2 ^ P.b * ∫ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ,
                  (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
                    * Real.exp (-(c * P.lamInf)
                        * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) :=
                integral_const_mul _ _
            _ ≤ 2 ^ P.b * ((C / 2) * (latMag (k.val - ℓ.val) + 1)
                  * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
                mul_le_mul_of_nonneg_left
                  (echo_col_bound_regionO_permode (β := c * P.lamInf) hβ hs hτ hC k ℓ
                    (one_le_rmag_kvec k) (one_le_rmag_kvec ℓ) hSmeas hSsub
                    (fun t ht => ht.2)) h2b
            _ = A2 * (latMag (k.val - ℓ.val) + 1)
                  * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
                rw [hA2]; ring
  calc (∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
      ≤ ∑' k : Lat d, ENNReal.ofReal (A2 * (latMag (k.val - ℓ.val) + 1)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
        ENNReal.tsum_le_tsum hperk
    _ ≤ ∑' m : LatticeVec d, ENNReal.ofReal (A2 * (latMag m + 1)
            * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun m => ENNReal.ofReal (A2 * (latMag m + 1)
            * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)))
    _ ≤ ∑' m : LatticeVec d, ENNReal.ofReal (A2 * Cg
            * Real.exp (-(c * P.lamInf / 2 / 2) * latMag m ^ s)) := by
        refine ENNReal.tsum_le_tsum (fun m => ENNReal.ofReal_le_ofReal ?_)
        have hw := hCg m
        have hEcomb : Real.exp (c * P.lamInf / 2 / 2 * latMag m ^ s)
            * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)
            = Real.exp (-(c * P.lamInf / 2 / 2) * latMag m ^ s) := by
          rw [← Real.exp_add]; congr 1; ring
        calc A2 * (latMag m + 1) * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)
            ≤ A2 * (Cg * Real.exp (c * P.lamInf / 2 / 2 * latMag m ^ s))
                * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left hw hA2nn
          _ = A2 * Cg
                * (Real.exp (c * P.lamInf / 2 / 2 * latMag m ^ s)
                    * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) := by ring
          _ = A2 * Cg * Real.exp (-(c * P.lamInf / 2 / 2) * latMag m ^ s) := by rw [hEcomb]
    _ = ENNReal.ofReal (A2 * Cg * echoLatConstD (d := d) (c * P.lamInf / 2 / 2) s) :=
        echo_regionO_tsum hγ hs hs1 hCCgnn
    _ = ENNReal.ofReal (2 ^ P.b * (C / 2) * Cg
          * echoLatConstD (d := d) (c * P.lamInf / 2 / 2) s) := by rw [hA2]

/-- **(11e deliverable) Resonant column bound, large-`τ` branch** (`τ ≥ 1`).  The
`[τ,2τ]` window mass `resColSum` is bounded by an absolute constant, uniformly in
`τ ≥ 1` and `ℓ`.  Window split (`col_window_split`) → resonant core (`col_echo_core_le`)
+ off-resonant (`col_echo_regionO_le`), each a finite constant. -/
theorem res_col_bound_large (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ ℓ : Lat d,
      resColSum P s c τ ℓ ≤ ENNReal.ofReal C := by
  have hs0 : 0 < s := by linarith
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hα : 0 ≤ echoAlpha s P.a :=
    le_of_lt (lt_trans zero_lt_one (one_lt_echoAlpha P.ha_lo hs1 ha'))
  set γ : ℝ := c * P.lamInf / 2 with hγ_def
  have hγ : 0 < γ := by rw [hγ_def]; have := mul_pos hc hlamInf; linarith
  have hγ2 : 0 < γ / 2 := by linarith
  obtain ⟨C_O2, hC_O2nn, hC_O2⟩ :=
    exists_regionO_sup_bound (γ := c * P.lamInf / 2) (s := s) (by linarith) hs0
  -- first-moment absorber `C_g`
  obtain ⟨C₁, hC₁pos, hb⟩ :=
    GevreyScalarInequalities.self_le_const_mul_exp_rpow (β := γ / 2) (s := s) hγ2 hs0
  set C_g : ℝ := C₁ + 2 with hCg_def
  have hC_gnn : 0 ≤ C_g := by rw [hCg_def]; linarith
  have hCg : ∀ m : LatticeVec d,
      latMag m + 1 ≤ C_g * Real.exp ((γ / 2) * latMag m ^ s) := by
    intro m
    set w : ℝ := latMag m with hw
    have hw0 : (0 : ℝ) ≤ w := latMag_nonneg m
    have hws : (0 : ℝ) ≤ w ^ s := Real.rpow_nonneg hw0 s
    have hE1 : (1 : ℝ) ≤ Real.exp ((γ / 2) * w ^ s) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg hγ2.le hws)
    have hEpos : (0 : ℝ) < Real.exp ((γ / 2) * w ^ s) := Real.exp_pos _
    rw [hCg_def]
    rcases lt_or_ge w 1 with hlt | hle
    · nlinarith [hE1, hC₁pos, hw0, hlt,
        mul_nonneg (by linarith [hC₁pos] : (0 : ℝ) ≤ C₁ + 2)
          (by linarith [hE1] : (0 : ℝ) ≤ Real.exp ((γ / 2) * w ^ s) - 1)]
    · nlinarith [hb w hle, hE1, hC₁pos, hEpos]
  set Ccore : ℝ := 2 ^ P.b * echoColScalarConst P s c * (d : ℝ)
      * (echoLatConst1 (c * P.lamInf / (4 * (d : ℝ))) s) ^ d with hCcore
  set CregO : ℝ := 2 ^ P.b * (C_O2 / 2) * C_g * echoLatConstD (d := d) (c * P.lamInf / 2 / 2) s
      with hCregO
  have hCcorenn : 0 ≤ Ccore :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (echoColScalarConst_nonneg P s c hα))
      (by positivity)) (pow_nonneg (echoLatConst1_nonneg _ _) d)
  have hCregOnn : 0 ≤ CregO :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg hC_O2nn (by norm_num))) hC_gnn) (echoLatConstD_nonneg _ _)
  refine ⟨Ccore + CregO, by linarith, fun τ hτ ℓ => ?_⟩
  have hτ0 : (0 : ℝ) ≤ τ := by linarith
  -- per-`k` lintegral window split
  have hsplit_k : ∀ k : Lat d, (∫⁻ t in Set.Icc τ (2 * τ), kernelE (Sch P s c) t τ k ℓ)
      = (∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
        + (∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, kernelE (Sch P s c) t τ k ℓ) := by
    intro k
    have hdisj : Disjoint (Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ)
        (Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ) := by
      apply Set.disjoint_left.mpr
      intro t htR htO
      simp only [Set.mem_inter_iff, Rescol, RegionOcol, Set.mem_setOf_eq] at htR htO
      linarith [htR.2, htO.2]
    conv_lhs => rw [col_window_split τ k ℓ]
    rw [MeasureTheory.lintegral_union
      (measurableSet_Icc.inter (measurableSet_RegionOcol τ k ℓ)) hdisj]
  have hcore := col_echo_core_le P hd hc hs hs1 ha' hτ ℓ
  have hregO := col_echo_regionO_le P hc hs0 hs1 hτ hC_O2nn hC_O2 hC_gnn hCg ℓ
  unfold resColSum
  calc (∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ), kernelE (Sch P s c) t τ k ℓ)
      = ∑' k : Lat d, ((∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
          + (∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)) := by
        exact tsum_congr hsplit_k
    _ = (∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ) ∩ Rescol τ k ℓ, kernelE (Sch P s c) t τ k ℓ)
          + ∑' k : Lat d, ∫⁻ t in Set.Icc τ (2 * τ) ∩ RegionOcol τ k ℓ,
              kernelE (Sch P s c) t τ k ℓ := ENNReal.tsum_add
    _ ≤ ENNReal.ofReal Ccore + ENNReal.ofReal CregO := add_le_add hcore hregO
    _ = ENNReal.ofReal (Ccore + CregO) := (ENNReal.ofReal_add hCcorenn hCregOnn).symm

/-- **(Column full range) Resonant column bound** over `[τ,2τ]`, all `τ ≥ 0`, `ℓ`.
Combines the landed small-`τ` branch `res_col_bound_small` with the new large-`τ`
`res_col_bound_large`. -/
theorem res_col_bound (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → ∀ ℓ : Lat d,
      resColSum P s c τ ℓ ≤ ENNReal.ofReal C := by
  obtain ⟨Cs, hCsnn, hsmall⟩ := res_col_bound_small P hc hs hs1
  obtain ⟨Cl, hClnn, hlarge⟩ := res_col_bound_large P hd hc hs hs1 ha'
  refine ⟨max Cs Cl, le_max_of_le_left hCsnn, fun τ hτ0 ℓ => ?_⟩
  rcases le_or_gt τ 1 with hle | hgt
  · exact (hsmall τ hτ0 hle ℓ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact (hlarge τ hgt.le ℓ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

/-- **(Corrected headline `thm:pre-b-echo`, resonant column form.)**  A single absolute
constant `C ≥ 0` bounds both the resonant **row** mass `echoRowSum` (uniformly in
`t ≥ 0`, `k`) and the resonant **column** mass `resColSum` over `[τ,2τ]` (uniformly
in `τ ≥ 0`, `ℓ`).  Placed alongside the legacy `[2τ,∞)` `echo_schur_bounds`. -/
theorem echo_schur_bounds_resonant (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ t : ℝ, 0 ≤ t → ∀ k : Lat d,
        echoRowSum P s c t k ≤ ENNReal.ofReal C) ∧
      (∀ τ : ℝ, 0 ≤ τ → ∀ ℓ : Lat d,
        resColSum P s c τ ℓ ≤ ENNReal.ofReal C) := by
  obtain ⟨C_row, hC_row0, hrow⟩ := echo_row_bound P hd hc hs hs1 ha'
  obtain ⟨C_col, hC_col0, hcol⟩ := res_col_bound P hd hc hs hs1 ha'
  refine ⟨max C_row C_col, le_max_of_le_left hC_row0, ?_, ?_⟩
  · intro t ht k
    exact (hrow t ht k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro τ hτ ℓ
    exact (hcol τ hτ ℓ).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

end LandauDamping.Echo
