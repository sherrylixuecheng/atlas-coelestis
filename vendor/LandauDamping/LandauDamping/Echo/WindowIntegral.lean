import LandauDamping.Echo.GainDecay

/-!
# Window integrals and the column deliverable (M005.m, M011.j, M011.k)

The non-parallel per-mode window integral bound on the `gramDet ≥ 1` branch, the
`τ`-uniform far-tail integral bound, and the column deliverable bounding
`echoColSum`.

Split from the former single-file `PDE/HarmonicAnalysis/EchoResonanceSum.lean`
(9,020 lines, 261 declarations). **Mechanical move only** -- no statement or proof
text was altered. Layering is linear: each submodule imports the previous one.

## Migration notes -- the velocity-frequency type

As in `Echo/GainDecay.lean`, every bracket carries its velocity-frequency slot in
`EuclideanSpace ℝ (Fin d) = WithLp 2 (Fin d → ℝ)` rather than the source's sup-normed
`PDEGeometry.X d = Fin d → ℝ`.  Statements are verbatim modulo that re-typing.  The two
proof-step differences are

* `GevreyScalarInequalities.self_le_const_mul_exp_rpow` now resolves in
  `AnalysisBase.FunctionSpaces.GevreyScalarInequalities` (same name, imported transitively
  through `Echo/ExponentAlgebra.lean`); and
* `latMag_sub_eq_rmag_kvec_sub`, which the source proved by unfolding
  `PeriodicBoxIntegrationByParts.latticeFreqSq` into a coordinate sum, is now the statement
  that `latticeToEuclidean` is additive on the mode difference
  (`CylinderFourier.latticeToEuclidean_apply`), after which both sides are the *same* norm.

The `τ`-uniform far-tail bound `echoColMajorantG_tail_integral_bound` estimates the **drift**
bracket `⟨k−ℓ, kt−ℓτ⟩`, which is not of the on-line form `⟨k, t•k⟩`, so no
`FrequencyLine`/`mixedBracket_onLine_*` lemma applies to it; its gain factor is consumed
wholesale through `echo_col_gain_le_dip` rather than re-estimated.

## Provenance

Migrated from `PDE/HarmonicAnalysis/EchoResonanceSum/WindowIntegral.lean` at TestProject tag
`phase4-echo-split` (`fb9f5ff`).  Statements verbatim modulo the velocity-frequency re-typing above.
-/

open MeasureTheory
open scoped ENNReal NNReal
open CylinderFourier PeriodicBox SchurTest

namespace LandauDamping.Echo

variable {d : ℕ}

/-! ### NON-parallel per-mode window integral bound (M005.m, `gramDet ≥ 1` branch)

The large-`τ` full-velocity crux for the `ℓ ∦ k` branch, where the perpendicular
velocity floor from the M005.l affine identity does the work the (gain-dropped
or drift-wing-only) shortcuts could not: the drift `kt − ℓτ` decomposes
*exactly* into an affine wing `A(t) = |k|·|t−t₁|` (minimizer
`t₁ = τ⟨k,ℓ⟩/|k|²`) and a `t`-INDEPENDENT perpendicular scale
`B = τ·√(gramDet k ℓ)/|k|` — `rmag(kt−ℓτ)² = A(t)² + B²`
(`mixedNorm_sq_affine`, divided through by `|k|² ≠ 0`).  Both `A(t) ≤ ρ(t)` and
`B ≤ ρ(t)` (Pythagorean domination), so the averaging bound `½(Aˢ+Bˢ) ≤ ρ(t)ˢ`
splits the joint decay `exp(−(cλ_∞)·⟨k−ℓ,kt−ℓτ⟩ˢ)` (via `echo_col_exp_split`)
into a `t`-independent `k`-decay factor, a `t`-independent `B`-factor, and a
translation-invariant `t`-decay profile in `A(t)`.  The gain is dropped
(`gain_le_one_fallback`, `≤ 1`) and the window length `t−τ ≤ τ` is used crudely
— **no gain-retention is needed on this branch**.  The residual
`τ·exp(−(cλ_∞/4)·Bˢ)/|k|` is bounded by the `x ↦ x·exp(−(cλ_∞/4)·xˢ)` sup at
`x = B` (since `gramDet ≥ 1 ⟹ √(gramDet) ≥ 1 ⟹ τ/|k| ≤ B`), giving a definite
`τ,k,ℓ`-uniform constant.  Feeds the dichotomy assembly (M005.o) together with
the parallel branch (M005.n). -/

/-- **Non-parallel per-mode window integral bound (M005.m).**  On the
`ℓ ∦ k` branch (`gramDet k ℓ ≥ 1`) and `τ ≥ 1`, the gain-retaining resonant
column majorant is integrable on the window `[τ,2τ]` and its integral is
bounded by `(|k|/|ℓ|)·exp(−(cλ_∞/2)|k−ℓ|ˢ)·C` for a definite nonnegative
constant `C`, uniformly in `τ ≥ 1` and the modes `k, ℓ`. -/
theorem resColMajorantG_window_integral_nonpar (P : LDParameters d) {s c : ℝ} (hc : 0 < c)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (k ℓ : Lat d), 1 ≤ gramDet k ℓ →
      IntegrableOn (fun t => resColMajorantG P s c τ ℓ k t) (Set.Icc τ (2 * τ)) volume ∧
        (∫ t in Set.Icc τ (2 * τ), resColMajorantG P s c τ ℓ k t)
          ≤ rmag (kvec k) / rmag (kvec ℓ)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) * C := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ0 : (0 : ℝ) ≤ c * P.lamInf := (mul_pos hc hlamInf).le
  have hβ2pos : 0 < c * P.lamInf / 2 := by have := mul_pos hc hlamInf; linarith
  have hβ4pos : 0 < c * P.lamInf / 4 := by have := mul_pos hc hlamInf; linarith
  -- Region-O style sup bound for `x ↦ x * exp(-(cλ∞/4)·x^s)` on ALL of `x ≥ 0`.
  obtain ⟨C0, hC00, hCbd0⟩ := exists_regionO_sup_bound_pow1 (γ := c * P.lamInf / 4) (s := s)
    hβ4pos hs0
  set M : ℝ := C0 / 100 with hMdef
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hMbd : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-(c * P.lamInf / 4) * x ^ s) ≤ M := by
    intro x hx
    have h100 : (0 : ℝ) ≤ 100 * x := by linarith
    have hraw := hCbd0 (100 * x) h100
    rw [show (100 * x) / 100 = x by ring] at hraw
    have hraw2 : 100 * (x * Real.exp (-(c * P.lamInf / 4) * x ^ s)) ≤ C0 := by
      calc 100 * (x * Real.exp (-(c * P.lamInf / 4) * x ^ s))
          = 100 * x * Real.exp (-(c * P.lamInf / 4) * x ^ s) := by ring
        _ ≤ C0 := hraw
    rw [hMdef]; linarith [hraw2]
  refine ⟨2 ^ P.b * M * echoConstM (c * P.lamInf / 4) s, ?_, ?_⟩
  · have h2b0 : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
    exact mul_nonneg (mul_nonneg h2b0 hM0) (echoConstM_nonneg _ _)
  · intro τ hτ1 k ℓ hgram
    have hτ0 : (0 : ℝ) ≤ τ := by linarith
    have ha1 : (1 : ℝ) ≤ rmag (kvec k) := one_le_rmag_kvec k
    have ha0 : (0 : ℝ) < rmag (kvec k) := lt_of_lt_of_le one_pos ha1
    have ha2ne : rmag (kvec k) ^ 2 ≠ 0 := pow_ne_zero 2 ha0.ne'
    have hgramnn : (0 : ℝ) ≤ gramDet k ℓ := gramDet_nonneg k ℓ
    have hsqrtgram1 : (1 : ℝ) ≤ Real.sqrt (gramDet k ℓ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
      exact Real.sqrt_le_sqrt hgram
    have hsqrtgram0 : (0 : ℝ) ≤ Real.sqrt (gramDet k ℓ) := Real.sqrt_nonneg _
    -- Affine minimizer and the perpendicular drift scale.
    set dot : ℝ := ∑ i, (k.val i : ℝ) * (ℓ.val i : ℝ) with hdotdef
    set t1 : ℝ := τ * dot / rmag (kvec k) ^ 2 with ht1def
    set B : ℝ := τ * Real.sqrt (gramDet k ℓ) / rmag (kvec k) with hBdef
    have hB0 : (0 : ℝ) ≤ B := by
      rw [hBdef]; exact div_nonneg (mul_nonneg hτ0 hsqrtgram0) ha0.le
    have htaua_le_B : τ / rmag (kvec k) ≤ B := by
      rw [hBdef]
      have hnum_le : τ * 1 ≤ τ * Real.sqrt (gramDet k ℓ) :=
        mul_le_mul_of_nonneg_left hsqrtgram1 hτ0
      have := (div_le_div_iff_of_pos_right ha0).mpr hnum_le
      simpa using this
    -- The exact Pythagorean split `ρ(t)² = A(t)² + B²` from the M005.l affine identity.
    have hsq : ∀ t : ℝ, rmag (modeVel t k - modeVel τ ℓ) ^ 2
        = (rmag (kvec k) * |t - t1|) ^ 2 + B ^ 2 := by
      intro t
      have haff := mixedNorm_sq_affine t τ k ℓ
      rw [← hdotdef] at haff
      have hgram_sq : Real.sqrt (gramDet k ℓ) ^ 2 = gramDet k ℓ := Real.sq_sqrt hgramnn
      have e1 : (rmag (kvec k) * |t - t1|) ^ 2 = rmag (kvec k) ^ 2 * (t - t1) ^ 2 := by
        rw [mul_pow, sq_abs]
      have e2 : rmag (kvec k) ^ 2 * (t - t1) = rmag (kvec k) ^ 2 * t - τ * dot := by
        rw [ht1def]; field_simp
      have e3 : rmag (kvec k) ^ 2 * B ^ 2 = τ ^ 2 * gramDet k ℓ := by
        rw [hBdef, div_pow, mul_pow, hgram_sq]
        field_simp
      apply mul_left_cancel₀ ha2ne
      rw [mul_add, e1, e3]
      have e4 : rmag (kvec k) ^ 2 * (rmag (kvec k) ^ 2 * (t - t1) ^ 2)
          = (rmag (kvec k) ^ 2 * (t - t1)) ^ 2 := by ring
      rw [e4, e2]
      exact haff
    -- Drift Pythagorean domination: `A(t)^s ≤ ρ(t)^s`, `B^s ≤ ρ(t)^s`.
    have hAle : ∀ t : ℝ, rmag (kvec k) * |t - t1| ≤ rmag (modeVel t k - modeVel τ ℓ) := by
      intro t
      have hρnn : (0 : ℝ) ≤ rmag (modeVel t k - modeVel τ ℓ) := rmag_nonneg _
      have hAnn : (0 : ℝ) ≤ rmag (kvec k) * |t - t1| :=
        mul_nonneg ha0.le (abs_nonneg _)
      have h1 : (rmag (kvec k) * |t - t1|) ^ 2 ≤ rmag (modeVel t k - modeVel τ ℓ) ^ 2 := by
        rw [hsq t]; nlinarith [sq_nonneg B]
      nlinarith [sq_nonneg (rmag (modeVel t k - modeVel τ ℓ) - rmag (kvec k) * |t - t1|),
        h1, hρnn, hAnn]
    have hBle : ∀ t : ℝ, B ≤ rmag (modeVel t k - modeVel τ ℓ) := by
      intro t
      have hρnn : (0 : ℝ) ≤ rmag (modeVel t k - modeVel τ ℓ) := rmag_nonneg _
      have h1 : B ^ 2 ≤ rmag (modeVel t k - modeVel τ ℓ) ^ 2 := by
        rw [hsq t]; nlinarith [sq_nonneg (rmag (kvec k) * |t - t1|)]
      nlinarith [sq_nonneg (rmag (modeVel t k - modeVel τ ℓ) - B), h1, hρnn, hB0]
    have hdrift_split : ∀ t : ℝ,
        Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)
              * Real.exp (-(c * P.lamInf / 4) * B ^ s) := by
      intro t
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hA1 : (rmag (kvec k) * |t - t1|) ^ s ≤ rmag (modeVel t k - modeVel τ ℓ) ^ s :=
        Real.rpow_le_rpow (mul_nonneg ha0.le (abs_nonneg _)) (hAle t) hs0.le
      have hB1 : B ^ s ≤ rmag (modeVel t k - modeVel τ ℓ) ^ s :=
        Real.rpow_le_rpow hB0 (hBle t) hs0.le
      nlinarith [hA1, hB1]
    -- Combine with the bracket split to bound the joint decay factor of the majorant.
    have hcombined : ∀ t : ℝ,
        Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)
              * Real.exp (-(c * P.lamInf / 4) * B ^ s) := by
      intro t
      have hsplit := echo_col_exp_split (β := c * P.lamInf) hs0.le hβ0 t τ k ℓ
      calc Real.exp (-(c * P.lamInf)
            * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
          ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s) := hsplit
        _ ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * (Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)
                  * Real.exp (-(c * P.lamInf / 4) * B ^ s)) :=
            mul_le_mul_of_nonneg_left (hdrift_split t) (Real.exp_pos _).le
        _ = _ := by ring
    -- Pointwise domination on the window `[τ,2τ]`.
    have hpoint : ∀ t ∈ Set.Icc τ (2 * τ),
        resColMajorantG P s c τ ℓ k t
          ≤ (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * τ
                * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                * Real.exp (-(c * P.lamInf / 4) * B ^ s))
            * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s) := by
      intro t ht
      obtain ⟨htτ, ht2τ⟩ := ht
      have ht0 : (0 : ℝ) ≤ t := le_trans hτ0 htτ
      have htτ' : (0 : ℝ) ≤ t - τ := by linarith
      have htτ_le : t - τ ≤ τ := by linarith
      have hgain_nn : (0 : ℝ) ≤
          Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) :=
        (Real.exp_pos _).le
      have hgain1 : Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) ≤ 1 :=
        gain_le_one_fallback P s t τ (mixedBracket k.val (modeVel t k)) ht0 hτ0 htτ
          (mixedBracket_nonneg _ _)
      have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
      have hRnn : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
      have hdec_nn : (0:ℝ) ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
          * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)
          * Real.exp (-(c * P.lamInf / 4) * B ^ s) :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le
      have hcoefnn : (0:ℝ) ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) :=
        mul_nonneg h2b0 hRnn
      calc resColMajorantG P s c τ ℓ k t
          = 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * (t - τ)
              * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := by
            unfold resColMajorantG; ring
        _ ≤ 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * τ * 1
              * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                  * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)
                  * Real.exp (-(c * P.lamInf / 4) * B ^ s)) := by
            apply mul_le_mul
            · apply mul_le_mul
              · exact mul_le_mul_of_nonneg_left htτ_le hcoefnn
              · exact hgain1
              · exact hgain_nn
              · exact mul_nonneg hcoefnn hτ0
            · exact hcombined t
            · exact (Real.exp_pos _).le
            · exact mul_nonneg (mul_nonneg hcoefnn hτ0) (by norm_num)
        _ = (2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * τ
                * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                * Real.exp (-(c * P.lamInf / 4) * B ^ s))
              * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s) := by ring
    -- Integrability on the compact window.
    have hIntNon : IntegrableOn (fun t => resColMajorantG P s c τ ℓ k t)
        (Set.Icc τ (2 * τ)) volume :=
      (continuous_resColMajorantG P s c τ ℓ k).integrableOn_Icc
    refine ⟨hIntNon, ?_⟩
    set COEF : ℝ := 2 ^ P.b * (rmag (kvec k) / rmag (kvec ℓ)) * τ
        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
        * Real.exp (-(c * P.lamInf / 4) * B ^ s) with hCOEFdef
    have hCOEFnn : (0 : ℝ) ≤ COEF := by
      rw [hCOEFdef]
      have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
      have hRnn : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ) := div_nonneg (rmag_nonneg _) (rmag_nonneg _)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2b0 hRnn) hτ0)
        (Real.exp_pos _).le) (Real.exp_pos _).le
    have hGcont : Continuous (fun t : ℝ =>
        COEF * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)) := by
      apply continuous_const.mul
      have hsub : Continuous (fun t : ℝ => rmag (kvec k) * |t - t1|) :=
        continuous_const.mul (continuous_id.sub continuous_const).abs
      exact (continuous_const.mul (hsub.rpow_const
        (fun t => Or.inr hs0.le))).rexp
    have hIntG : IntegrableOn (fun t => COEF
        * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s))
        (Set.Icc τ (2 * τ)) volume := hGcont.integrableOn_Icc
    -- Reduce the profile identity `∫_ℝ exp(-(cλ∞/4)(a|t-t1|)^s) dt = a⁻¹·echoConstM(cλ∞/4,s)`.
    have hF0even : ∀ w : ℝ, Real.exp (-(c * P.lamInf / 4) * |(-w)| ^ s)
        = Real.exp (-(c * P.lamInf / 4) * |w| ^ s) := by
      intro w; rw [abs_neg]
    have hF0int : Integrable (fun w : ℝ => Real.exp (-(c * P.lamInf / 4) * |w| ^ s)) :=
      integrable_exp_neg_rpow_abs hβ4pos hs0
    have haffine := integral_comp_affine_even (b := rmag (kvec k) * t1) (ℓ := rmag (kvec k))
      ha0.ne' (fun w => Real.exp (-(c * P.lamInf / 4) * |w| ^ s)) hF0int hF0even
    have hAeq : (fun t : ℝ => Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s))
        = (fun t : ℝ => Real.exp (-(c * P.lamInf / 4)
            * |rmag (kvec k) * t1 - rmag (kvec k) * t| ^ s)) := by
      funext t
      congr 2
      rw [show rmag (kvec k) * t1 - rmag (kvec k) * t = -(rmag (kvec k) * (t - t1)) by ring,
        abs_neg, abs_mul, abs_of_pos ha0]
    have hIntR : Integrable (fun t : ℝ =>
        Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s)) := by
      rw [hAeq]; exact haffine.1
    have hEval : (∫ t : ℝ, Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s))
        = (rmag (kvec k))⁻¹ * echoConstM (c * P.lamInf / 4) s := by
      rw [hAeq, show echoConstM (c * P.lamInf / 4) s
          = ∫ w : ℝ, Real.exp (-(c * P.lamInf / 4) * |w| ^ s) from rfl]
      have hval := haffine.2
      rw [abs_of_pos ha0] at hval
      exact hval
    calc (∫ t in Set.Icc τ (2 * τ), resColMajorantG P s c τ ℓ k t)
        ≤ ∫ t in Set.Icc τ (2 * τ), COEF
            * Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s) :=
          setIntegral_mono_on hIntNon hIntG measurableSet_Icc hpoint
      _ = COEF * ∫ t in Set.Icc τ (2 * τ),
            Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s) := by
          rw [integral_const_mul]
      _ ≤ COEF * ∫ t : ℝ, Real.exp (-(c * P.lamInf / 4) * (rmag (kvec k) * |t - t1|) ^ s) := by
          apply mul_le_mul_of_nonneg_left _ hCOEFnn
          exact setIntegral_le_integral hIntR (ae_of_all _ (fun t => (Real.exp_pos _).le))
      _ = COEF * ((rmag (kvec k))⁻¹ * echoConstM (c * P.lamInf / 4) s) := by rw [hEval]
      _ = (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * (2 ^ P.b * ((τ / rmag (kvec k)) * Real.exp (-(c * P.lamInf / 4) * B ^ s))
                * echoConstM (c * P.lamInf / 4) s) := by
          rw [hCOEFdef]; field_simp
      _ ≤ (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * (2 ^ P.b * (B * Real.exp (-(c * P.lamInf / 4) * B ^ s))
                * echoConstM (c * P.lamInf / 4) s) := by
          have h1 : (τ / rmag (kvec k)) * Real.exp (-(c * P.lamInf / 4) * B ^ s)
              ≤ B * Real.exp (-(c * P.lamInf / 4) * B ^ s) :=
            mul_le_mul_of_nonneg_right htaua_le_B (Real.exp_pos _).le
          have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
          have hRnn2 : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ) :=
            div_nonneg (rmag_nonneg _) (rmag_nonneg _)
          have hEcm : (0:ℝ) ≤ echoConstM (c * P.lamInf / 4) s := echoConstM_nonneg _ _
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg hRnn2 (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2b0) hEcm
      _ ≤ (rmag (kvec k) / rmag (kvec ℓ))
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * (2 ^ P.b * M * echoConstM (c * P.lamInf / 4) s) := by
          have h2b0 : (0 : ℝ) ≤ (2 : ℝ) ^ P.b := Real.rpow_nonneg (by norm_num) _
          have hRnn2 : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ) :=
            div_nonneg (rmag_nonneg _) (rmag_nonneg _)
          have hEcm : (0:ℝ) ≤ echoConstM (c * P.lamInf / 4) s := echoConstM_nonneg _ _
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg hRnn2 (Real.exp_pos _).le)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMbd B hB0) h2b0) hEcm

set_option maxHeartbeats 800000 in
/-- **(Per-`t` non-resonant small-time row bound.)**  The load-bearing per-`t` lemma behind
`nonres_row_bound_small`: for a fixed `0 < t ≤ 1` and a `RegionO` sup constant `C_O`, the
non-resonant row mass is bounded by the absolute constant `(Ares + AO)·echoLatConstD`, exactly as
the resonant `echo_row_smalltime_le`.  Factored out so the heavy `Res`/`RegionO` decomposition has
its own elaboration budget (`C_O` kept as an opaque hypothesis). -/
theorem nonResRow_smalltime_le (P : LDParameters d) {s c t : ℝ} (hc : 0 < c)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (htpos : 0 < t) (ht1 : t ≤ 1)
    {C_O : ℝ} (hC_Onn : 0 ≤ C_O)
    (hC_O : ∀ y : ℝ, 0 ≤ y →
      y * Real.exp (-(c * P.lamInf / 2) * (y / 100) ^ s) ≤ C_O) (k : Lat d) :
    nonResRowSum P s c t k
      ≤ ENNReal.ofReal
          (2 ^ P.b * (100 / 99 * (3 / 8)) * echoLatConstD (d := d) (c * P.lamInf / 2) s
            + 2 ^ P.b * (C_O * (3 / 8)) * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
    have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
    have hβ : 0 < c * P.lamInf := mul_pos hc hlamInf
    have h2b : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
    have hb0 : (0 : ℝ) ≤ P.b := by linarith [P.hb]
    have ht0 : (0 : ℝ) ≤ t := htpos.le
    have ht0' : (0 : ℝ) ≤ t := htpos.le
    set Ares : ℝ := 2 ^ P.b * (100 / 99 * (3 / 8)) with hAres
    set AO : ℝ := 2 ^ P.b * (C_O * (3 / 8)) with hAO
    have hAresnn : 0 ≤ Ares := by rw [hAres]; positivity
    have hAOnn : 0 ≤ AO := by rw [hAO]; positivity
    have hLatnn : 0 ≤ echoLatConstD (d := d) (c * P.lamInf / 2) s := echoLatConstD_nonneg _ _
    have httle : t / 2 ≤ t := by linarith
    have hjt_le2 : jbr t ≤ 2 := by
      rw [jbr_real]
      calc Real.sqrt (1 + t ^ 2)
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by nlinarith [ht1, ht0])
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hjtb_le : jbr t ^ P.b ≤ 2 ^ P.b := Real.rpow_le_rpow (jbr_pos t).le hjt_le2 hb0
    have hinj : Function.Injective (fun ℓ : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
      intro a b hab
      apply Subtype.ext
      funext i
      have h2 : k.val i - a.val i = k.val i - b.val i := by
        have := congrFun hab i; simpa only [Pi.sub_apply] using this
      omega
    have hInt_Icc : (∫ τ in Set.Icc (0 : ℝ) (t / 2), (t - τ)) = 3 * t ^ 2 / 8 := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ t / 2),
        intervalIntegral.integral_comp_sub_left (fun x => x) t, integral_id]
      ring
    have hIntS_le : ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Set.Icc 0 (t / 2) →
        (∫ τ in S, (t - τ)) ≤ 3 * t ^ 2 / 8 := by
      intro S hSm hSsub
      rw [← hInt_Icc]
      refine setIntegral_mono_set
        (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc ?_ (Filter.EventuallySubset.of_subset hSsub)
      exact (ae_restrict_iff' measurableSet_Icc).mpr
        (ae_of_all _ fun τ hτ => sub_nonneg.mpr (le_trans (Set.mem_Icc.mp hτ).2 httle))
    -- Resonant-core per-ℓ bound
    have hperℓ_res : ∀ ℓ : Lat d,
        ∫⁻ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ
          ≤ ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
      intro ℓ
      have hSmeas : MeasurableSet (Set.Icc 0 (t / 2) ∩ Res t k ℓ) :=
        measurableSet_Icc.inter (measurableSet_Res t k ℓ)
      have hSsub : Set.Icc 0 (t / 2) ∩ Res t k ℓ ⊆ Set.Icc 0 (t / 2) := Set.inter_subset_left
      by_cases hres : ∃ τ ∈ Set.Icc (0 : ℝ) (t / 2),
          rmag (modeVel t k - modeVel τ ℓ) < (1 / 100) * rmag (kvec k) * t
      · have hℓpos : 0 < rmag (kvec ℓ) := lt_of_lt_of_le one_pos (one_le_rmag_kvec ℓ)
        have hkl : rmag (kvec k) ≤ (100 / 99) * rmag (kvec ℓ) :=
          k_le_of_resonant_nonres t htpos k ℓ hres
        have hratio : rmag (kvec k) / rmag (kvec ℓ) ≤ 100 / 99 := by
          rw [div_le_iff₀ hℓpos]; linarith [hkl]
        have hpt : ∀ τ ∈ Set.Icc 0 (t / 2) ∩ Res t k ℓ,
            rowMajorantNR P s c t k ℓ τ
              ≤ (2 ^ P.b * (100 / 99) * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s))
                * (t - τ) := by
          intro τ hτ
          obtain ⟨hτlo, hτhi⟩ := hSsub hτ
          have hτt : τ ≤ t := le_trans hτhi httle
          have htmτ : 0 ≤ t - τ := by linarith
          have hsplit : (1 / 2) * (latMag (k.val - ℓ.val) ^ s
                + rmag (modeVel t k - modeVel τ ℓ) ^ s)
              ≤ mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s :=
            half_add_rpow_le_mixedBracket_rpow hs0.le (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ)
          have hexpsplit : Real.exp (-(c * P.lamInf)
                * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
              ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hsplit, hβ.le,
              Real.rpow_nonneg (rmag_nonneg (modeVel t k - modeVel τ ℓ)) s]
          have hcoef : jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
              ≤ 2 ^ P.b * (100 / 99)
                * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) :=
            mul_le_mul (mul_le_mul hjtb_le hratio
              (div_nonneg (rmag_nonneg _) (rmag_nonneg _)) h2b)
              hexpsplit (Real.exp_pos _).le (by positivity)
          calc rowMajorantNR P s c t k ℓ τ
              = (jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
                  * Real.exp (-(c * P.lamInf)
                      * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) * (t - τ) := by
                unfold rowMajorantNR; ring
            _ ≤ (2 ^ P.b * (100 / 99)
                  * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) * (t - τ) :=
                mul_le_mul_of_nonneg_right hcoef htmτ
        calc ∫⁻ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ
            ≤ ENNReal.ofReal (∫ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, rowMajorantNR P s c t k ℓ τ) :=
              kernelE_setLIntegral_le_ofReal_NR P hc ht0' k ℓ hSmeas hSsub
          _ ≤ ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
              apply ENNReal.ofReal_le_ofReal
              calc ∫ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, rowMajorantNR P s c t k ℓ τ
                  ≤ ∫ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ,
                      (2 ^ P.b * (100 / 99)
                        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) * (t - τ) := by
                    apply setIntegral_mono_on
                    · exact ((continuous_rowMajorantNR P s c t k ℓ).integrableOn_Icc).mono_set hSsub
                    · exact ((continuous_const.mul
                        (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set hSsub
                    · exact hSmeas
                    · exact hpt
                  _ = (2 ^ P.b * (100 / 99)
                        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s))
                      * ∫ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, (t - τ) := integral_const_mul _ _
                  _ ≤ (2 ^ P.b * (100 / 99)
                        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) * (3 * t ^ 2 / 8) :=
                      mul_le_mul_of_nonneg_left (hIntS_le _ hSmeas hSsub) (by positivity)
                  _ ≤ Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by
                      rw [hAres]
                      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht1, ht0]
                      have hEnn : (0 : ℝ)
                          ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) :=
                        (Real.exp_pos _).le
                      have hkey : 2 ^ P.b * (100 / 99)
                            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) * (3 * t ^ 2 / 8)
                          = (2 ^ P.b * (100 / 99 * (3 / 8))
                              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) * t ^ 2 := by
                          ring
                      rw [hkey]
                      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h2b
                        (by norm_num : (0 : ℝ) ≤ 100 / 99 * (3 / 8))) hEnn)
                        (show (0 : ℝ) ≤ 1 - t ^ 2 by linarith [ht2])]
      · have hempty : Set.Icc 0 (t / 2) ∩ Res t k ℓ = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro τ ⟨hτI, hτR⟩
          exact hres ⟨τ, hτI, hτR⟩
        rw [hempty, MeasureTheory.Measure.restrict_empty, MeasureTheory.lintegral_zero_measure]
        exact zero_le
    -- Off-resonant per-ℓ bound
    have hperℓ_O : ∀ ℓ : Lat d,
        ∫⁻ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ
          ≤ ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
      intro ℓ
      have hk1 : 1 ≤ rmag (kvec k) := one_le_rmag_kvec k
      have hℓ1 : 1 ≤ rmag (kvec ℓ) := one_le_rmag_kvec ℓ
      have hK0 : 0 ≤ rmag (kvec k) := by linarith
      have hLpos : 0 < rmag (kvec ℓ) := by linarith
      have hSmeas : MeasurableSet (Set.Icc 0 (t / 2) ∩ RegionO t k ℓ) :=
        measurableSet_Icc.inter (measurableSet_RegionO t k ℓ)
      have hSsub : Set.Icc 0 (t / 2) ∩ RegionO t k ℓ ⊆ Set.Icc 0 (t / 2) := Set.inter_subset_left
      have hpt : ∀ τ ∈ Set.Icc 0 (t / 2) ∩ RegionO t k ℓ,
          rowMajorantNR P s c t k ℓ τ
            ≤ (2 ^ P.b * rmag (kvec k)
                * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                  * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s))) * (t - τ) := by
        intro τ hτ
        obtain ⟨hτlo, hτhi⟩ := hSsub hτ
        have hτt : τ ≤ t := le_trans hτhi httle
        have htmτ : 0 ≤ t - τ := by linarith
        have hsplit : (1 / 2) * (latMag (k.val - ℓ.val) ^ s
              + rmag (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s :=
          half_add_rpow_le_mixedBracket_rpow hs0.le (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ)
        have hexpsplit : Real.exp (-(c * P.lamInf)
              * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [hsplit, hβ.le]
        have hWlow : (1 / 100) * rmag (kvec k) * t ≤ rmag (modeVel t k - modeVel τ ℓ) := hτ.2
        have hWlow0 : (0 : ℝ) ≤ (1 / 100) * rmag (kvec k) * t := by positivity
        have hWrpow : ((1 / 100) * rmag (kvec k) * t) ^ s
            ≤ rmag (modeVel t k - modeVel τ ℓ) ^ s := Real.rpow_le_rpow hWlow0 hWlow hs0.le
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
        have hcoef : jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ 2 ^ P.b * rmag (kvec k)
              * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)) :=
          mul_le_mul (mul_le_mul hjtb_le hratio
            (div_nonneg (rmag_nonneg _) (rmag_nonneg _)) h2b)
            hexp_final (Real.exp_pos _).le (by positivity)
        calc rowMajorantNR P s c t k ℓ τ
            = (jbr t ^ P.b * (rmag (kvec k) / rmag (kvec ℓ))
                * Real.exp (-(c * P.lamInf)
                    * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s)) * (t - τ) := by
              unfold rowMajorantNR; ring
          _ ≤ (2 ^ P.b * rmag (kvec k)
                * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                  * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s))) * (t - τ) :=
              mul_le_mul_of_nonneg_right hcoef htmτ
      calc ∫⁻ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ
          ≤ ENNReal.ofReal (∫ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, rowMajorantNR P s c t k ℓ τ) :=
            kernelE_setLIntegral_le_ofReal_NR P hc ht0' k ℓ hSmeas hSsub
        _ ≤ ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) := by
            apply ENNReal.ofReal_le_ofReal
            calc ∫ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, rowMajorantNR P s c t k ℓ τ
                ≤ ∫ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ,
                    (2 ^ P.b * rmag (kvec k)
                      * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                        * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                      * (t - τ) := by
                  apply setIntegral_mono_on
                  · exact ((continuous_rowMajorantNR P s c t k ℓ).integrableOn_Icc).mono_set hSsub
                  · exact ((continuous_const.mul
                      (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set hSsub
                  · exact hSmeas
                  · exact hpt
                _ = (2 ^ P.b * rmag (kvec k)
                      * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                        * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                    * ∫ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, (t - τ) := integral_const_mul _ _
                _ ≤ (2 ^ P.b * rmag (kvec k)
                      * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                        * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                    * (3 * t ^ 2 / 8) :=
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
                          * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s) ≤ C_O :=
                      le_trans (mul_le_mul_of_nonneg_right hKt2 hEW0) hCy
                    have hcoefnn : (0 : ℝ)
                        ≤ 2 ^ P.b * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) * (3 / 8) := by
                      positivity
                    calc (2 ^ P.b * rmag (kvec k)
                            * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                              * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s)))
                          * (3 * t ^ 2 / 8)
                        = (rmag (kvec k) * t ^ 2
                            * Real.exp (-(c * P.lamInf / 2) * ((1 / 100) * rmag (kvec k) * t) ^ s))
                          * (2 ^ P.b * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) * (3 / 8)) := by
                          ring
                      _ ≤ C_O
                          * (2 ^ P.b * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) * (3 / 8)) :=
                          mul_le_mul_of_nonneg_right hstep hcoefnn
                      _ = 2 ^ P.b * (C_O * (3 / 8))
                          * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) := by ring
    -- window split + `ℓ`-sum assembly
    have hNR_split : nonResRowSum P s c t k
        = (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
          + (∑' ℓ : Lat d,
              ∫⁻ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ) := by
      unfold nonResRowSum
      rw [← ENNReal.tsum_add]
      apply tsum_congr
      intro ℓ
      have hdisj : Disjoint (Set.Icc 0 (t / 2) ∩ Res t k ℓ) (Set.Icc 0 (t / 2) ∩ RegionO t k ℓ) := by
        rw [Set.disjoint_left]
        rintro τ ⟨_, hR⟩ ⟨_, hO⟩
        simp only [Res, RegionO, Set.mem_setOf_eq] at hR hO
        exact absurd hR (not_lt.mpr hO)
      have hcover : Set.Icc (0 : ℝ) (t / 2)
          = (Set.Icc 0 (t / 2) ∩ Res t k ℓ) ∪ (Set.Icc 0 (t / 2) ∩ RegionO t k ℓ) := by
        rw [← Set.inter_union_distrib_left]
        have hu : Res t k ℓ ∪ RegionO t k ℓ = Set.univ := by
          ext τ
          simp only [Res, RegionO, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          exact lt_or_ge _ _
        rw [hu, Set.inter_univ]
      conv_lhs => rw [hcover]
      rw [MeasureTheory.lintegral_union (measurableSet_Icc.inter (measurableSet_RegionO t k ℓ)) hdisj]
    rw [hNR_split]
    have hRes : (∑' ℓ : Lat d,
          ∫⁻ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
      calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
          ≤ ∑' ℓ : Lat d,
              ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
            ENNReal.tsum_le_tsum hperℓ_res
        _ ≤ ∑' m : LatticeVec d,
              ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) :=
            ENNReal.tsum_comp_le_tsum_of_injective hinj
              (fun m => ENNReal.ofReal (Ares * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)))
        _ = ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
            echo_regionO_tsum hβ hs0 hs1 hAresnn
    have hReg : (∑' ℓ : Lat d,
          ∫⁻ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ENNReal.ofReal (AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) := by
      calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
          ≤ ∑' ℓ : Lat d,
              ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)) :=
            ENNReal.tsum_le_tsum hperℓ_O
        _ ≤ ∑' m : LatticeVec d,
              ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)) :=
            ENNReal.tsum_comp_le_tsum_of_injective hinj
              (fun m => ENNReal.ofReal (AO * Real.exp (-(c * P.lamInf / 2) * latMag m ^ s)))
        _ = ENNReal.ofReal (AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
            echo_regionO_tsum hβ hs0 hs1 hAOnn
    calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2) ∩ Res t k ℓ, kernelE (Sch P s c) t τ k ℓ)
          + (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc 0 (t / 2) ∩ RegionO t k ℓ, kernelE (Sch P s c) t τ k ℓ)
        ≤ ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s)
            + ENNReal.ofReal (AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) := add_le_add hRes hReg
      _ = ENNReal.ofReal (Ares * echoLatConstD (d := d) (c * P.lamInf / 2) s
            + AO * echoLatConstD (d := d) (c * P.lamInf / 2) s) :=
          (ENNReal.ofReal_add (mul_nonneg hAresnn hLatnn) (mul_nonneg hAOnn hLatnn)).symm

/-- **Non-resonant row bound, small-time branch `0 ≤ t ≤ 1` (M004.e, `lemma_001` half).**  For
`0 ≤ t ≤ 1` the non-resonant row mass `nonResRowSum P s c t k` is bounded by an absolute constant,
uniformly in `t` and `k`.  `t = 0` is trivial (the window `[0,0]` is null); for `0 < t` the
per-`t` lemma `nonResRow_smalltime_le` supplies the (already `t`-uniform) bound, with the `RegionO`
sup constant `C_O` obtained once from `exists_regionO_sup_bound_pow1`.  Companion to the large-time
branch `nonres_row_bound_large`; the two are combined by `nonres_row_bound` (M004.f). -/
theorem nonres_row_bound_small (P : LDParameters d) {s c : ℝ} (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ k : Lat d,
      nonResRowSum P s c t k ≤ ENNReal.ofReal C := by
  have hs0 : 0 < s := by linarith
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hβ : 0 < c * P.lamInf := mul_pos hc hlamInf
  have h2b : (0 : ℝ) ≤ 2 ^ P.b := Real.rpow_nonneg (by norm_num) _
  have hLatnn : 0 ≤ echoLatConstD (d := d) (c * P.lamInf / 2) s := echoLatConstD_nonneg _ _
  obtain ⟨C_O, hC_Onn, hC_O⟩ :=
    exists_regionO_sup_bound_pow1 (γ := c * P.lamInf / 2) (s := s) (by linarith) hs0
  refine ⟨2 ^ P.b * (100 / 99 * (3 / 8)) * echoLatConstD (d := d) (c * P.lamInf / 2) s
        + 2 ^ P.b * (C_O * (3 / 8)) * echoLatConstD (d := d) (c * P.lamInf / 2) s,
      add_nonneg (mul_nonneg (mul_nonneg h2b (by norm_num)) hLatnn)
        (mul_nonneg (mul_nonneg h2b (mul_nonneg hC_Onn (by norm_num))) hLatnn), ?_⟩
  intro t ht0 ht1 k
  rcases eq_or_lt_of_le ht0 with htz | htpos
  · -- `t = 0`: the window `[0,0]` is null, so `nonResRowSum = 0`.
    have hzero : nonResRowSum P s c 0 k = 0 := by
      unfold nonResRowSum
      simp only [show (0 : ℝ) / 2 = 0 by norm_num]
      have hμ : volume (Set.Icc (0 : ℝ) 0) = 0 := by rw [Real.volume_Icc]; simp
      calc (∑' ℓ : Lat d, ∫⁻ τ in Set.Icc (0 : ℝ) 0, kernelE (Sch P s c) 0 τ k ℓ)
          = ∑' _ℓ : Lat d, (0 : ℝ≥0∞) :=
            tsum_congr (fun ℓ => setLIntegral_measure_zero _ _ hμ)
        _ = 0 := tsum_zero
    rw [← htz, hzero]
    exact zero_le
  · exact nonResRow_smalltime_le P hc hs0 hs1 htpos ht1 hC_Onn hC_O k

/-- **Non-resonant row bound, all `t ≥ 0` (`lemma_001`, `lem:P06-nonres`).**  The non-resonant
row mass `nonResRowSum P s c t k` is bounded by a single absolute constant `C`, uniformly in
`t ≥ 0` and `k`.  Assembled from the two time branches: `nonres_row_bound_large` (`t ≥ 1`,
M004.d) and `nonres_row_bound_small` (`0 ≤ t ≤ 1`, M004.e), combining their constants by
`max`.  The quantifier order is `C` before `t, k` (uniform constant).  Constant dependencies:
`d, s, c, P.b, P.a, P.delta, P.lamInf, P.lam0, P.c1` (through the two branch constants).  The
hypothesis `hd : 0 < d` is carried for bundle uniformity with `echo_row_bound`; this half does
not use it directly.  Consumed by M006 as `C_nr` in `rowSum_Sch_eq = nonResRowSum + echoRowSum`. -/
theorem nonres_row_bound (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ k : Lat d,
      nonResRowSum P s c t k ≤ ENNReal.ofReal C := by
  obtain ⟨C_large, hC_large_nn, hC_large⟩ := nonres_row_bound_large P hc hs hs1 ha'
  obtain ⟨C_small, _hC_small_nn, hC_small⟩ := nonres_row_bound_small P hc hs hs1
  refine ⟨max C_large C_small, le_max_of_le_left hC_large_nn, ?_⟩
  intro t ht k
  rcases le_total t 1 with ht1 | ht1
  · exact (hC_small t ht ht1 k).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · exact (hC_large t ht1 k).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

/-- The dip-evaluated gain rate `G₁·2^{−a/2}` (a definite positive real) of the column
**far tail** `t ∈ [2τ,∞)`: the rate of `echo_col_gain_le_dip`, obtained from the far-tail rate
`echoColGainRate` by eliminating `τ` via `⟨τ⟩^a ≤ ⟨t⟩^a` on `2τ ≤ t`. -/
noncomputable def echoColGainRateDip (P : LDParameters d) : ℝ :=
  echoColGainRate P * (2 : ℝ) ^ (-(P.a) / 2)

theorem echoColGainRateDip_pos (P : LDParameters d) : 0 < echoColGainRateDip P :=
  mul_pos (echoColGainRate_pos P) (Real.rpow_pos_of_pos (by norm_num) _)

/-- **`lemma_009` dip corollary (M011.h).**  Eliminating `τ` from the gain
majorant: on `2τ ≤ t`, `t ≥ 1`, the gain is bounded by the pure `t`-power decay
`exp(−G₁·2^{−a/2}·t^{s−a})`.  Since `2τ ≤ t` forces `⟨τ⟩^a ≤ ⟨t⟩^a ≤ (√2·t)^a =
2^{a/2}·t^a`, one has `tˢ/⟨τ⟩^a ≥ 2^{−a/2}·t^{s−a}`, so the `echo_col_gain_le`
bound `exp(−G₁·tˢ/⟨τ⟩^a)` deepens to this `τ`-free form (with `s − a > 0`). -/
theorem echo_col_gain_le_dip (P : LDParameters d) {s : ℝ} (hs1 : s ≤ 1)
    (ha' : P.a < (3 * s - 1) / 2)
    {t τ : ℝ} (ht : 1 ≤ t) (hτ0 : 0 ≤ τ) (hτ2 : 2 * τ ≤ t) (k : Lat d) :
    Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
      ≤ Real.exp (-(echoColGainRateDip P) * t ^ (s - P.a)) := by
  have hs0 : 0 ≤ s := by linarith [P.ha_lo, ha']
  refine le_trans (echo_col_gain_le P hs0 ht hτ0 hτ2 k) ?_
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht_pos : (0 : ℝ) < t := by linarith
  have hτt : τ ≤ t := by linarith
  have ha0 : 0 ≤ P.a := P.ha_lo.le
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hjτa : 0 < jbr τ ^ P.a := Real.rpow_pos_of_pos (jbr_pos τ) _
  have hgpos := echoColGainRate_pos P
  -- `t^s = t^{s-a}·t^a`
  have hts : t ^ (s - P.a) * t ^ P.a = t ^ s := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  -- `2^{-a/2}·√2^a = 1`
  have hsqrt2a : (2 : ℝ) ^ (-(P.a) / 2) * Real.sqrt 2 ^ P.a = 1 := by
    have h1 : Real.sqrt 2 ^ P.a = (2 : ℝ) ^ (P.a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h2pos.le]; congr 1; ring
    rw [h1, ← Real.rpow_add h2pos,
      show -(P.a) / 2 + P.a / 2 = (0 : ℝ) from by ring, Real.rpow_zero]
  -- `⟨τ⟩ ≤ ⟨t⟩ ≤ √2·t`
  have hjbr_mono : jbr τ ≤ jbr t := by
    rw [jbr_real τ, jbr_real t]
    exact Real.sqrt_le_sqrt (by nlinarith [hτ0, hτt])
  have hbtau_le : jbr τ ≤ Real.sqrt 2 * t := le_trans hjbr_mono (jbr_le_sqrt_two_mul ht)
  -- `2^{-a/2}·⟨τ⟩^a ≤ t^a`
  have hpow : (2 : ℝ) ^ (-(P.a) / 2) * jbr τ ^ P.a ≤ t ^ P.a := by
    have hjbrtau_a : jbr τ ^ P.a ≤ (Real.sqrt 2 * t) ^ P.a :=
      Real.rpow_le_rpow (jbr_pos τ).le hbtau_le ha0
    have hprod : (Real.sqrt 2 * t) ^ P.a = Real.sqrt 2 ^ P.a * t ^ P.a :=
      Real.mul_rpow (Real.sqrt_nonneg 2) ht0
    calc (2 : ℝ) ^ (-(P.a) / 2) * jbr τ ^ P.a
        ≤ (2 : ℝ) ^ (-(P.a) / 2) * (Real.sqrt 2 * t) ^ P.a :=
          mul_le_mul_of_nonneg_left hjbrtau_a (Real.rpow_nonneg h2pos.le _)
      _ = ((2 : ℝ) ^ (-(P.a) / 2) * Real.sqrt 2 ^ P.a) * t ^ P.a := by rw [hprod]; ring
      _ = 1 * t ^ P.a := by rw [hsqrt2a]
      _ = t ^ P.a := one_mul _
  -- `2^{-a/2}·t^{s-a}·⟨τ⟩^a ≤ t^s`
  have hts_sa_nn : 0 ≤ t ^ (s - P.a) := Real.rpow_nonneg ht0 _
  have hXY : (2 : ℝ) ^ (-(P.a) / 2) * t ^ (s - P.a) * jbr τ ^ P.a ≤ t ^ s := by
    calc (2 : ℝ) ^ (-(P.a) / 2) * t ^ (s - P.a) * jbr τ ^ P.a
        = t ^ (s - P.a) * ((2 : ℝ) ^ (-(P.a) / 2) * jbr τ ^ P.a) := by ring
      _ ≤ t ^ (s - P.a) * t ^ P.a := mul_le_mul_of_nonneg_left hpow hts_sa_nn
      _ = t ^ s := hts
  have hmain2 : echoColGainRateDip P * t ^ (s - P.a)
      ≤ echoColGainRate P * t ^ s / jbr τ ^ P.a := by
    rw [le_div_iff₀ hjτa]
    unfold echoColGainRateDip
    calc echoColGainRate P * (2 : ℝ) ^ (-(P.a) / 2) * t ^ (s - P.a) * jbr τ ^ P.a
        = echoColGainRate P
            * ((2 : ℝ) ^ (-(P.a) / 2) * t ^ (s - P.a) * jbr τ ^ P.a) := by ring
      _ ≤ echoColGainRate P * t ^ s := mul_le_mul_of_nonneg_left hXY hgpos.le
  rw [Real.exp_le_exp]
  have e1 : -(echoColGainRate P) * t ^ s / jbr τ ^ P.a
      = -(echoColGainRate P * t ^ s / jbr τ ^ P.a) := by ring
  have e2 : -(echoColGainRateDip P) * t ^ (s - P.a)
      = -(echoColGainRateDip P * t ^ (s - P.a)) := by ring
  rw [e1, e2]
  exact neg_le_neg hmain2

/-! ### τ-uniform far-tail integral bound (M011.j — analytic heart)

The gain-retaining column majorant `echoColMajorantG` has a `τ`-uniformly bounded
`∫_{[2τ,∞)}` integral (the crux of DECISION A, which the gain-dropped majorant
failed).  Two ingredients combine, each already isolated upstream:

* the **gain** kills the polynomial `⟨t⟩^b·(t−τ)` *pointwise* — the dip corollary
  `echo_col_gain_le_dip` (M011.h) bounds the gain by the pure `t`-power decay
  `exp(−G′·t^{s−a})` (`s−a>0`), and a general exp-beats-poly bound
  (`rpow_mul_exp_neg_rpow_bounded`, built on
  `GevreyScalarInequalities.self_le_const_mul_exp_rpow`) turns
  `⟨t⟩^b·(t−τ)·gain` into an **absolute** constant `√2^b·(M+1)`, uniform in `τ,k,ℓ`;
* the **drift** makes the residual `t`-integral converge `τ`-uniformly — the
  reverse-triangle bound `rmag_modeVel_sub_ge` gives `drift ≥ |k|·|t−t₀|` with the
  dip `t₀ = τ|ℓ|/|k|`, and since `|k| ≥ 1` the drift decay dominates the
  translation-invariant Gevrey profile `exp(−(cλ_∞/2)|t−t₀|^s)`, whose full-line
  integral is the finite `echoConstM (cλ_∞/2) s`.

The `t`-independent `k`-decay factor `exp(−(cλ_∞/2)·|k−ℓ|^s)` is pulled out by
`echo_col_exp_split` and carried verbatim into the bound (it feeds the `k`-sum in
M011.k; the tail integral itself provides no `k`-summability, by design). -/

/-- **(M011.j exp-beats-poly helper.)**  For real exponents `p, q > 0` and rate
`D > 0`, the map `t ↦ t^p · exp(−D·t^q)` is bounded on `[1,∞)` by a finite
nonnegative constant.  Route: `self_le_const_mul_exp_rpow` at exponent `q/p` and
rate `D/2` gives `t^p ≤ C·exp((D/2)·t^q)` (substituting `r = t^p`), whence
`t^p·exp(−D·t^q) ≤ C·exp(−(D/2)·t^q) ≤ C`. -/
theorem rpow_mul_exp_neg_rpow_bounded {p q D : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 1 ≤ t → t ^ p * Real.exp (-D * t ^ q) ≤ M := by
  obtain ⟨C, hC, hCbd⟩ :=
    GevreyScalarInequalities.self_le_const_mul_exp_rpow (show (0 : ℝ) < D / 2 by linarith)
      (div_pos hq hp)
  refine ⟨C, hC.le, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  have htp1 : (1 : ℝ) ≤ t ^ p := by
    calc (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
      _ ≤ t ^ p := Real.rpow_le_rpow (by norm_num) ht hp.le
  have hb := hCbd (t ^ p) htp1
  have hpow : (t ^ p) ^ (q / p) = t ^ q := by
    rw [← Real.rpow_mul ht0.le]; congr 1; field_simp
  rw [hpow] at hb
  have htq0 : (0 : ℝ) ≤ t ^ q := (Real.rpow_pos_of_pos ht0 q).le
  calc t ^ p * Real.exp (-D * t ^ q)
      ≤ (C * Real.exp (D / 2 * t ^ q)) * Real.exp (-D * t ^ q) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = C * Real.exp (D / 2 * t ^ q + -D * t ^ q) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ C * 1 := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [htq0, hD])
    _ = C := mul_one C

/-- **(M005.r1 — CORRECTED constrained-interior 2-parameter exp-beats-poly helper.)**
The interior-dip profile `(m/K)·exp(−D·K^s·τ^{s−a−1}·m)` on the *constrained* region
`m ∈ [τ/K, τ]` is bounded by a `(τ,K,m)`-uniform constant.  This is the faithful
constrained-interior statement authorized by the human resolution
`A_double_prime_constrained_interior_r1`: the abstract touch-5 form
`(τ/K)·exp(−D·K^{s−1}·τ^{s−a}) ≤ C` was numerically FALSE (it dropped a factor `1/K`;
`sup_K ~ √τ`), whereas carrying `m` and the two-sided constraint `τ/K ≤ m ≤ τ` restores
boundedness.

Route (unified exponent halving, avoiding the maximizer-location case split): with
`γ = D·K^s·τ^{s−a−1} > 0`,
`(m/K)·e^{−γm} = (1/K)·[m·e^{−γm/2}]·e^{−γm/2} ≤ (1/K)·(2/γ)·e^{−(γ/2)(τ/K)}`
(the first factor via `x ≤ e^x`, the second via `m ≥ τ/K`)
`= (2/D)·K^{−(1+s)}·τ^{1−s+a}·e^{−(D/2)·K^{s−1}·τ^{s−a}}`.  A `K² ≤ τ` vs `τ < K²` split
closes it: for `K² ≤ τ`, `K^{s−1}·τ^{s−a} ≥ τ^{(3s−1)/2−a}` (`> 0` by `ha'`) reduces to
`rpow_mul_exp_neg_rpow_bounded` at `(p = 1−s+a, q = (3s−1)/2−a, D/2)`; for `τ < K²`,
`τ/K² ≤ 1` so the exponential is dropped.  Consumed by the coupled column window crux
(`m ≥ τ/K` is the lattice coupling `K·m ≥ τ`). -/
theorem resCol_interiorDip_bounded {s a D : ℝ}
    (hs : 1/3 < s) (hs1 : s ≤ 1) (ha : 0 < a) (ha' : a < (3*s-1)/2) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ K : ℝ, 1 ≤ K → ∀ m : ℝ,
      (τ / K ≤ m ∧ m ≤ τ) →
      (m / K) * Real.exp (-D * K ^ s * τ ^ (s - a - 1) * m) ≤ C := by
  have hs0 : 0 < s := by linarith
  have hp : 0 < 1 - s + a := by linarith
  have hq : 0 < (3 * s - 1) / 2 - a := by linarith
  obtain ⟨M, hM0, hMbd⟩ :=
    rpow_mul_exp_neg_rpow_bounded (p := 1 - s + a) (q := (3 * s - 1) / 2 - a) (D := D / 2)
      hp hq (by linarith)
  refine ⟨(2 / D) * (M + 1), by positivity, ?_⟩
  rintro τ hτ K hK m ⟨hm_lo, hm_hi⟩
  have hτ0 : (0 : ℝ) < τ := by linarith
  have hK0 : (0 : ℝ) < K := by linarith
  have hKs : (0 : ℝ) < K ^ s := Real.rpow_pos_of_pos hK0 s
  have hτe : (0 : ℝ) < τ ^ (s - a - 1) := Real.rpow_pos_of_pos hτ0 _
  -- γ := D * K^s * τ^(s-a-1)
  set G : ℝ := D * K ^ s * τ ^ (s - a - 1) with hG
  have hGpos : 0 < G := by rw [hG]; positivity
  clear_value G
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  -- rewrite exponent to -(G * m)
  have harg : -D * K ^ s * τ ^ (s - a - 1) * m = -(G * m) := by rw [hG]; ring
  rw [harg]
  -- key algebra identities
  have hK1 : K ^ (s - 1) = K ^ s / K := by rw [Real.rpow_sub hK0, Real.rpow_one]
  have hτ1 : τ ^ (s - a) = τ ^ (s - a - 1) * τ := by
    rw [← Real.rpow_add_one hτ0.ne']; congr 1; ring
  have hKKs : K * K ^ s = K ^ (1 + s) := by rw [Real.rpow_add hK0, Real.rpow_one]
  -- MIDDLE BOUND
  have hme : m * Real.exp (-(G / 2) * m) ≤ 2 / G := by
    have hy : (G / 2) * m ≤ Real.exp ((G / 2) * m) := by
      have := Real.add_one_le_exp ((G / 2) * m); linarith
    have h1 : (G / 2) * m * Real.exp (-(G / 2) * m) ≤ 1 := by
      calc (G / 2) * m * Real.exp (-(G / 2) * m)
          ≤ Real.exp ((G / 2) * m) * Real.exp (-(G / 2) * m) :=
            mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hrw : m * Real.exp (-(G / 2) * m)
        = (2 / G) * ((G / 2) * m * Real.exp (-(G / 2) * m)) := by
      field_simp
    rw [hrw]
    have h2G : (0 : ℝ) ≤ 2 / G := by positivity
    calc (2 / G) * ((G / 2) * m * Real.exp (-(G / 2) * m))
        ≤ (2 / G) * 1 := mul_le_mul_of_nonneg_left h1 h2G
      _ = 2 / G := mul_one _
  have hexp_dip : Real.exp (-(G / 2) * m) ≤ Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a)) := by
    apply Real.exp_le_exp.mpr
    -- -(G/2)*m ≤ -(D/2)*K^(s-1)*τ^(s-a),  since m ≥ τ/K and (G/2)*(τ/K) = (D/2)*K^(s-1)*τ^(s-a)
    have hcoef : (D / 2) * K ^ (s - 1) * τ ^ (s - a) = (G / 2) * (τ / K) := by
      rw [hK1, hτ1, hG]; ring
    have hstep : (G / 2) * (τ / K) ≤ (G / 2) * m :=
      mul_le_mul_of_nonneg_left hm_lo (by positivity)
    nlinarith [hcoef, hstep]
  have hmid : (m / K) * Real.exp (-(G * m))
      ≤ (2 / (K * G)) * Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a)) := by
    have hsplit : Real.exp (-(G * m)) = Real.exp (-(G / 2) * m) * Real.exp (-(G / 2) * m) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (m / K) * Real.exp (-(G * m))
        = (1 / K) * (m * Real.exp (-(G / 2) * m)) * Real.exp (-(G / 2) * m) := by
          rw [hsplit]; ring
      _ ≤ (1 / K) * (2 / G) * Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a)) := by
          apply mul_le_mul _ hexp_dip (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left hme (by positivity)
      _ = (2 / (K * G)) * Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a)) := by
          ring
  refine le_trans hmid ?_
  -- K*G in the useful form
  have hKGe : K * G = D * K ^ (1 + s) * τ ^ (s - a - 1) := by rw [hG, ← hKKs]; ring
  by_cases hKt : K ^ (2 : ℝ) ≤ τ
  · -- CASE A:  K² ≤ τ
    have hKpow : (K ^ (2 : ℝ)) ^ ((s - 1) / 2) = K ^ (s - 1) := by
      rw [← Real.rpow_mul hK0.le]; congr 1; ring
    have hmono : τ ^ ((s - 1) / 2) ≤ K ^ (s - 1) := by
      have h1 : τ ^ ((s - 1) / 2) ≤ (K ^ (2 : ℝ)) ^ ((s - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hK0 2) hKt (by linarith)
      rwa [hKpow] at h1
    have hexpge : τ ^ ((3 * s - 1) / 2 - a) ≤ K ^ (s - 1) * τ ^ (s - a) := by
      have e : τ ^ ((s - 1) / 2) * τ ^ (s - a) = τ ^ ((3 * s - 1) / 2 - a) := by
        rw [← Real.rpow_add hτ0]; congr 1; ring
      calc τ ^ ((3 * s - 1) / 2 - a) = τ ^ ((s - 1) / 2) * τ ^ (s - a) := e.symm
        _ ≤ K ^ (s - 1) * τ ^ (s - a) :=
            mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hτ0.le _)
    have hE : Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a))
        ≤ Real.exp (-(D / 2) * τ ^ ((3 * s - 1) / 2 - a)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hexpge (show (0 : ℝ) ≤ D / 2 by linarith)]
    -- 2/(K*G) ≤ (2/D) * τ^(1-s+a)
    have hτinv : (τ ^ (s - a - 1))⁻¹ = τ ^ (1 - s + a) := by
      rw [← Real.rpow_neg hτ0.le]; congr 1; ring
    have hKpow1 : (1 : ℝ) ≤ K ^ (1 + s) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 + s) := (Real.one_rpow _).symm
        _ ≤ K ^ (1 + s) := Real.rpow_le_rpow (by norm_num) hK (by linarith)
    have hKG : D * τ ^ (s - a - 1) ≤ K * G := by
      rw [hKGe]
      calc D * τ ^ (s - a - 1) = D * τ ^ (s - a - 1) * 1 := (mul_one _).symm
        _ ≤ D * τ ^ (s - a - 1) * K ^ (1 + s) :=
            mul_le_mul_of_nonneg_left hKpow1
              (mul_nonneg hD.le (Real.rpow_pos_of_pos hτ0 (s - a - 1)).le)
        _ = D * K ^ (1 + s) * τ ^ (s - a - 1) := by ring
    have hDτpos : (0 : ℝ) < D * τ ^ (s - a - 1) := by positivity
    have hbound1 : 2 / (K * G) ≤ (2 / D) * τ ^ (1 - s + a) := by
      have step1 : 2 / (K * G) ≤ 2 / (D * τ ^ (s - a - 1)) := by
        gcongr
      have step2 : 2 / (D * τ ^ (s - a - 1)) = (2 / D) * τ ^ (1 - s + a) := by
        rw [← hτinv]; ring
      exact step1.trans (le_of_eq step2)
    calc (2 / (K * G)) * Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a))
        ≤ ((2 / D) * τ ^ (1 - s + a)) * Real.exp (-(D / 2) * τ ^ ((3 * s - 1) / 2 - a)) := by
          apply mul_le_mul hbound1 hE (Real.exp_pos _).le
          exact mul_nonneg (by positivity) (Real.rpow_nonneg hτ0.le _)
      _ = (2 / D) * (τ ^ (1 - s + a) * Real.exp (-(D / 2) * τ ^ ((3 * s - 1) / 2 - a))) := by ring
      _ ≤ (2 / D) * M := by
          apply mul_le_mul_of_nonneg_left (hMbd τ hτ) (by positivity)
      _ ≤ (2 / D) * (M + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · -- CASE B:  τ < K²
    have hKt' : τ ≤ K ^ (2 : ℝ) := (not_le.mp hKt).le
    have hexpB : Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a)) ≤ 1 := by
      have hnn : (0 : ℝ) ≤ D / 2 * K ^ (s - 1) * τ ^ (s - a) :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hK0.le _)) (Real.rpow_nonneg hτ0.le _)
      calc Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a))
          ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [hnn])
        _ = 1 := Real.exp_zero
    have hone : (1 : ℝ) ≤ K ^ (1 + s) * τ ^ (s - a - 1) := by
      have h2 : (K ^ (2 : ℝ)) ^ (s - a - 1) ≤ τ ^ (s - a - 1) :=
        Real.rpow_le_rpow_of_nonpos hτ0 hKt' (by linarith)
      have h3 : K ^ (1 + s) * (K ^ (2 : ℝ)) ^ (s - a - 1) = K ^ (3 * s - 2 * a - 1) := by
        rw [← Real.rpow_mul hK0.le, ← Real.rpow_add hK0]; congr 1; ring
      have h4 : (1 : ℝ) ≤ K ^ (3 * s - 2 * a - 1) := by
        calc (1 : ℝ) = (1 : ℝ) ^ (3 * s - 2 * a - 1) := (Real.one_rpow _).symm
          _ ≤ K ^ (3 * s - 2 * a - 1) := Real.rpow_le_rpow (by norm_num) hK (by linarith)
      calc (1 : ℝ) ≤ K ^ (3 * s - 2 * a - 1) := h4
        _ = K ^ (1 + s) * (K ^ (2 : ℝ)) ^ (s - a - 1) := h3.symm
        _ ≤ K ^ (1 + s) * τ ^ (s - a - 1) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hK0.le _)
    have hDKG : D ≤ K * G := by
      rw [hKGe]
      calc D = D * 1 := (mul_one D).symm
        _ ≤ D * (K ^ (1 + s) * τ ^ (s - a - 1)) := mul_le_mul_of_nonneg_left hone hD.le
        _ = D * K ^ (1 + s) * τ ^ (s - a - 1) := by ring
    have hKGpos : 0 < K * G := lt_of_lt_of_le hD hDKG
    calc (2 / (K * G)) * Real.exp (-(D / 2) * K ^ (s - 1) * τ ^ (s - a))
        ≤ (2 / (K * G)) * 1 :=
          mul_le_mul_of_nonneg_left hexpB (by positivity)
      _ = 2 / (K * G) := mul_one _
      _ ≤ 2 / D := by gcongr
      _ ≤ (2 / D) * (M + 1) := by nlinarith [hM0, show (0:ℝ) ≤ 2 / D by positivity]

/-- **Continuity of the column majorant in the output time `t`** (for the
domination-based integrability argument in the far-tail bound).  Every factor is a
continuous function of `t`, mirroring the `measurable_Sch` continuity block. -/
theorem continuous_echoColMajorantG (P : LDParameters d) (s c τ : ℝ) (ℓ k : Lat d) :
    Continuous (fun t => echoColMajorantG P s c τ ℓ k t) := by
  unfold echoColMajorantG
  have hjb : Continuous (fun t : ℝ => jbr t ^ P.b) :=
    continuous_jbr.rpow_const (fun t => Or.inl (jbr_pos t).ne')
  have hsub : Continuous (fun t : ℝ => t - τ) := continuous_id.sub continuous_const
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
  have hmb2 : Continuous (fun t : ℝ => mixedBracket k.val (modeVel t k) ^ s) :=
    ((continuous_mixedBracket_snd k.val).comp (continuous_modeVel k)).rpow_const
      (fun t => Or.inl (mixedBracket_pos _ _).ne')
  have hexp2 : Continuous (fun t : ℝ =>
      Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)) :=
    (((continuous_lam P).sub continuous_const).mul hmb2).rexp
  exact ((((continuous_const.mul hjb).mul hsub).mul hexp1).mul hexp2)

/-- **(M011.j deliverable — τ-uniform far-tail integral bound.)**  There is a
definite finite nonnegative constant `C` (depending only on the parameters, uniform
in `τ ≥ 0` and in the modes `k, ℓ`) such that the column majorant is integrable on
the far tail `[2τ,∞)` and its integral is dominated by
`(|k|/|ℓ|)·exp(−(cλ_∞/2)|k−ℓ|^s)·C`.  This discharges the `IntegrableOn` hypothesis
of `kernelE_colG_setLIntegral_le_ofReal` and feeds the `k`-sum in M011.k. -/
theorem echoColMajorantG_tail_integral_bound (P : LDParameters d) {s c : ℝ}
    (hc : 0 < c) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ), 0 ≤ τ → ∀ (k ℓ : Lat d),
      IntegrableOn (fun t => echoColMajorantG P s c τ ℓ k t) (Set.Ici (2 * τ)) volume ∧
        (∫ t in Set.Ici (2 * τ), echoColMajorantG P s c τ ℓ k t)
          ≤ rmag (kvec k) / rmag (kvec ℓ)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s) * C := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hs0 : 0 ≤ s := by linarith [P.ha_lo, ha']
  have hspos : 0 < s := by linarith [P.ha_lo, ha']
  have hb0 : 0 ≤ P.b := by linarith [P.hb]
  have hβ2pos : 0 < c * P.lamInf / 2 := by have := mul_pos hc hlamInf; linarith
  have hβ0 : (0 : ℝ) ≤ c * P.lamInf := (mul_pos hc hlamInf).le
  have hq : 0 < s - P.a := echo_sub_pos hs1 ha'
  have hp : 0 < P.b + 1 := by linarith [P.hb]
  obtain ⟨M, hM0, hMbd⟩ := rpow_mul_exp_neg_rpow_bounded hp hq (echoColGainRateDip_pos P)
  refine ⟨Real.sqrt 2 ^ P.b * (M + 1) * echoConstM (c * P.lamInf / 2) s, ?_, ?_⟩
  · exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg 2) _) (by linarith)) (echoConstM_nonneg _ _)
  · intro τ hτ0 k ℓ
    have ha1 : (1 : ℝ) ≤ rmag (kvec k) := one_le_rmag_kvec k
    have ha0 : (0 : ℝ) < rmag (kvec k) := lt_of_lt_of_le one_pos ha1
    set t0 : ℝ := τ * rmag (kvec ℓ) / rmag (kvec k) with ht0_def
    have hCb0 : (0 : ℝ) ≤ Real.sqrt 2 ^ P.b * (M + 1) :=
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg 2) _) (by linarith)
    have hRnn : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ) :=
      div_nonneg (rmag_nonneg _) (rmag_nonneg _)
    have hCOEF0 : (0 : ℝ) ≤ rmag (kvec k) / rmag (kvec ℓ)
        * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
        * (Real.sqrt 2 ^ P.b * (M + 1)) :=
      mul_nonneg (mul_nonneg hRnn (Real.exp_pos _).le) hCb0
    -- Edrift is integrable over `ℝ` (translation of the Gevrey profile).
    have hEdr_int : Integrable
        (fun t => Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s)) volume := by
      simpa using (integrable_exp_neg_rpow_abs hβ2pos hspos).comp_sub_right t0
    have hKEdr_int : Integrable
        (fun t => rmag (kvec k) / rmag (kvec ℓ)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * (Real.sqrt 2 ^ P.b * (M + 1))
          * Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s)) volume :=
      hEdr_int.const_mul _
    -- The pointwise majorant on the far tail.
    have hpoint : ∀ t ∈ Set.Ici (2 * τ),
        echoColMajorantG P s c τ ℓ k t
          ≤ rmag (kvec k) / rmag (kvec ℓ)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * (Real.sqrt 2 ^ P.b * (M + 1))
            * Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s) := by
      intro t ht
      have ht2 : 2 * τ ≤ t := ht
      have ht0nn : (0 : ℝ) ≤ t := by linarith
      have htτ : τ ≤ t := by linarith
      have htmτ : (0 : ℝ) ≤ t - τ := by linarith
      -- poly · gain ≤ absolute constant `√2^b·(M+1)`
      have hpg : jbr t ^ P.b * (t - τ)
          * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
          ≤ Real.sqrt 2 ^ P.b * (M + 1) := by
        have hgain_nn : (0 : ℝ) ≤
            Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) :=
          (Real.exp_pos _).le
        by_cases ht1 : 1 ≤ t
        · have ht_pos : (0 : ℝ) < t := by linarith
          have hjbr : jbr t ≤ Real.sqrt 2 * t := jbr_le_sqrt_two_mul ht1
          have e3 : t ^ P.b * t = t ^ (P.b + 1) := by
            rw [Real.rpow_add ht_pos, Real.rpow_one]
          have h1 : jbr t ^ P.b ≤ Real.sqrt 2 ^ P.b * t ^ P.b := by
            rw [← Real.mul_rpow (Real.sqrt_nonneg 2) ht0nn]
            exact Real.rpow_le_rpow (jbr_pos t).le hjbr hb0
          have hpoly : jbr t ^ P.b * (t - τ) ≤ Real.sqrt 2 ^ P.b * t ^ (P.b + 1) := by
            calc jbr t ^ P.b * (t - τ)
                ≤ jbr t ^ P.b * t :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (jbr_pos t).le _)
              _ ≤ (Real.sqrt 2 ^ P.b * t ^ P.b) * t := mul_le_mul_of_nonneg_right h1 ht0nn
              _ = Real.sqrt 2 ^ P.b * t ^ (P.b + 1) := by rw [mul_assoc, e3]
          have hgain := echo_col_gain_le_dip P hs1 ha' ht1 hτ0 ht2 k
          calc jbr t ^ P.b * (t - τ)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
              ≤ (Real.sqrt 2 ^ P.b * t ^ (P.b + 1))
                  * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) :=
                mul_le_mul_of_nonneg_right hpoly hgain_nn
            _ ≤ (Real.sqrt 2 ^ P.b * t ^ (P.b + 1))
                  * Real.exp (-(echoColGainRateDip P) * t ^ (s - P.a)) :=
                mul_le_mul_of_nonneg_left hgain
                  (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
                    (Real.rpow_nonneg ht0nn _))
            _ = Real.sqrt 2 ^ P.b
                  * (t ^ (P.b + 1) * Real.exp (-(echoColGainRateDip P) * t ^ (s - P.a))) := by
                ring
            _ ≤ Real.sqrt 2 ^ P.b * M :=
                mul_le_mul_of_nonneg_left (hMbd t ht1) (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
            _ ≤ Real.sqrt 2 ^ P.b * (M + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
        · replace ht1 : t < 1 := not_le.mp ht1
          have hjbr1 : jbr t ≤ Real.sqrt 2 := by
            rw [jbr_real]
            exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ht0nn (by linarith : (0:ℝ) ≤ 1 - t)])
          have hpoly1 : jbr t ^ P.b * (t - τ) ≤ Real.sqrt 2 ^ P.b := by
            have hh : jbr t ^ P.b ≤ Real.sqrt 2 ^ P.b := Real.rpow_le_rpow (jbr_pos t).le hjbr1 hb0
            calc jbr t ^ P.b * (t - τ)
                ≤ Real.sqrt 2 ^ P.b * (t - τ) := mul_le_mul_of_nonneg_right hh htmτ
              _ ≤ Real.sqrt 2 ^ P.b * 1 :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
              _ = Real.sqrt 2 ^ P.b := mul_one _
          have hgain1 :
              Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) ≤ 1 := by
            rw [← Real.exp_zero]
            apply Real.exp_le_exp.mpr
            have hfb := lam_sub_ge_timegap_fallback P ht0nn hτ0 htτ
            have hRHSnn : (0 : ℝ) ≤
                (P.delta * P.a / 2) * (t ^ 2 - τ ^ 2) / jbr t ^ (P.a + 2) := by
              apply div_nonneg
              · exact mul_nonneg (div_nonneg (mul_nonneg P.hdelta.le P.ha_lo.le) (by norm_num))
                  (by nlinarith [htτ, hτ0])
              · exact (Real.rpow_pos_of_pos (jbr_pos t) _).le
            have hla : lam P t - lam P τ ≤ 0 := by linarith
            have hmb : (0 : ℝ) ≤ mixedBracket k.val (modeVel t k) ^ s :=
              Real.rpow_nonneg (mixedBracket_nonneg _ _) _
            exact mul_nonpos_iff.mpr (Or.inr ⟨hla, hmb⟩)
          calc jbr t ^ P.b * (t - τ)
                * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s)
              ≤ Real.sqrt 2 ^ P.b
                  * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s) :=
                mul_le_mul_of_nonneg_right hpoly1 hgain_nn
            _ ≤ Real.sqrt 2 ^ P.b * 1 :=
                mul_le_mul_of_nonneg_left hgain1 (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
            _ = Real.sqrt 2 ^ P.b := mul_one _
            _ ≤ Real.sqrt 2 ^ P.b * (M + 1) := by
                nlinarith [mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg 2) P.b) hM0]
      -- bracket split (pulls out the t-independent k-decay factor)
      have hsplit := echo_col_exp_split (β := c * P.lamInf) hs0 hβ0 t τ k ℓ
      -- drift decay ≤ translation-invariant Gevrey profile at the dip `t0`
      have hdrift_ge : |t - t0| ≤ rmag (modeVel t k - modeVel τ ℓ) := by
        have hrev := rmag_modeVel_sub_ge t τ ht0nn hτ0 k ℓ
        have hid : rmag (kvec k) * (t - t0) = t * rmag (kvec k) - τ * rmag (kvec ℓ) := by
          rw [ht0_def]; field_simp
        rw [← hid, abs_mul, abs_of_pos ha0] at hrev
        calc |t - t0| ≤ rmag (kvec k) * |t - t0| := le_mul_of_one_le_left (abs_nonneg _) ha1
          _ ≤ rmag (modeVel t k - modeVel τ ℓ) := hrev
      have hDdrEdr :
          Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s)
            ≤ Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow (abs_nonneg _) hdrift_ge hs0)
          (by linarith)
      calc echoColMajorantG P s c τ ℓ k t
          = rmag (kvec k) / rmag (kvec ℓ)
              * (jbr t ^ P.b * (t - τ)
                  * Real.exp ((lam P t - lam P τ) * mixedBracket k.val (modeVel t k) ^ s))
              * Real.exp (-(c * P.lamInf)
                  * mixedBracket (k.val - ℓ.val) (modeVel t k - modeVel τ ℓ) ^ s) := by
            unfold echoColMajorantG; ring
        _ ≤ rmag (kvec k) / rmag (kvec ℓ) * (Real.sqrt 2 ^ P.b * (M + 1))
              * (Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
                  * Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s)) := by
            apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left hpg hRnn
            · exact hsplit
            · exact (Real.exp_pos _).le
            · exact mul_nonneg hRnn hCb0
        _ = rmag (kvec k) / rmag (kvec ℓ)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * (Real.sqrt 2 ^ P.b * (M + 1))
              * Real.exp (-(c * P.lamInf / 2) * rmag (modeVel t k - modeVel τ ℓ) ^ s) := by ring
        _ ≤ rmag (kvec k) / rmag (kvec ℓ)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * (Real.sqrt 2 ^ P.b * (M + 1))
              * Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s) :=
            mul_le_mul_of_nonneg_left hDdrEdr hCOEF0
    -- integrability on the far tail by domination
    have hInt : IntegrableOn (fun t => echoColMajorantG P s c τ ℓ k t)
        (Set.Ici (2 * τ)) volume := by
      refine Integrable.mono' hKEdr_int.integrableOn
        (continuous_echoColMajorantG P s c τ ℓ k).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ (fun t ht => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg
        (echoColMajorantG_nonneg P (le_trans (by linarith : τ ≤ 2 * τ) ht) ℓ k)]
      exact hpoint t ht
    refine ⟨hInt, ?_⟩
    calc (∫ t in Set.Ici (2 * τ), echoColMajorantG P s c τ ℓ k t)
        ≤ ∫ t in Set.Ici (2 * τ), rmag (kvec k) / rmag (kvec ℓ)
              * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
              * (Real.sqrt 2 ^ P.b * (M + 1))
            * Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s) :=
          setIntegral_mono_on hInt hKEdr_int.integrableOn measurableSet_Ici hpoint
      _ = rmag (kvec k) / rmag (kvec ℓ)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * (Real.sqrt 2 ^ P.b * (M + 1))
          * ∫ t in Set.Ici (2 * τ), Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s) := by
          rw [integral_const_mul]
      _ ≤ rmag (kvec k) / rmag (kvec ℓ)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
            * (Real.sqrt 2 ^ P.b * (M + 1))
          * ∫ t, Real.exp (-(c * P.lamInf / 2) * |t - t0| ^ s) := by
          apply mul_le_mul_of_nonneg_left _ hCOEF0
          exact setIntegral_le_integral hEdr_int (ae_of_all _ (fun t => (Real.exp_pos _).le))
      _ = rmag (kvec k) / rmag (kvec ℓ)
            * Real.exp (-(c * P.lamInf / 2) * latMag (k.val - ℓ.val) ^ s)
          * (Real.sqrt 2 ^ P.b * (M + 1) * echoConstM (c * P.lamInf / 2) s) := by
          rw [show echoConstM (c * P.lamInf / 2) s
              = ∫ w, Real.exp (-(c * P.lamInf / 2) * |w| ^ s) from rfl]
          rw [integral_sub_right_eq_self (fun w => Real.exp (-(c * P.lamInf / 2) * |w| ^ s)) t0]
          ring

/-! ### Column deliverable: `echoColSum` is bounded by an absolute constant (M011.k)

The column analog of `echo_row_bound`.  Assemble the per-mode `ℝ≥0∞` bound
(the M011.g `∫⁻`-bridge `kernelE_colG_setLIntegral_le_ofReal`, whose
integrability hypothesis is now discharged by the M011.j far-tail integral
bound `echoColMajorantG_tail_integral_bound`) and sum over the output mode `k`.

The `k`-sum uses the shift `k ↦ k − ℓ` over the lattice: the nonnegative
`ℝ≥0∞` sum over `Lat d` (nonzero modes) is enlarged to the full lattice
`LatticeVec d` (`ENNReal.tsum_comp_le_tsum_of_injective`, exactly as in the row
assembly), on which the shift `j = k − ℓ` is a clean `ℓ`-independent bijection.
The amplitude `‖k‖/‖ℓ‖ = |k|/|ℓ|` is bounded by `|j| + 1` (triangle inequality
`|k| ≤ |j| + |ℓ|`, `rmag_add_le`, and `|ℓ| ≥ 1`, `one_le_rmag_kvec`), so the
`k`-sum reduces to the first-moment lattice tail
`∑'_j (|j| + 1)·exp(−γ·|j|ˢ)` with `γ = c·λ_∞/2`.  Absorbing the polynomial
`|j| + 1` into *half* the Gevrey rate (`self_le_const_mul_exp_rpow` at rate
`γ/2`) reduces it to `(C_col_tail·C_g)·S_s(γ/2)` — the finite Euclidean lattice
tail `echoLatConstD (γ/2) s` (`echo_regionO_tsum`), uniform in `τ` and `ℓ`. -/

/-- `latMag (k − ℓ) = rmag (kvec k − kvec ℓ)`: the integer lattice magnitude of
the mode difference equals the real Euclidean magnitude of the coordinate
difference (same radicand after the `ℤ → ℝ` cast).  After the re-typing both sides are the
*same* norm, so all that is left is additivity of `latticeToEuclidean` on the difference. -/
theorem latMag_sub_eq_rmag_kvec_sub (k ℓ : Lat d) :
    latMag (k.val - ℓ.val) = rmag (kvec k - kvec ℓ) := by
  have hvec : CylinderFourier.latticeToEuclidean (k.val - ℓ.val) = kvec k - kvec ℓ := by
    ext i
    simp only [kvec, CylinderFourier.latticeToEuclidean_apply, WithLp.ofLp_sub, Pi.sub_apply]
    push_cast
    ring
  rw [latMag_eq_rmag, hvec]

/-- **(M011.k deliverable, column half.)**  The far-tail **column** mass
`echoColSum` is bounded by an absolute constant, uniformly in `τ ≥ 0` and the
nonzero inner mode `ℓ`.  Per-mode: the far-tail `∫⁻` of the concrete kernel is
`≤ ofReal` of the far-tail integral of the gain-retaining majorant
(`kernelE_colG_setLIntegral_le_ofReal`), which is `τ`-uniformly bounded by
`(|k|/|ℓ|)·exp(−(c·λ_∞/2)·|k−ℓ|ˢ)·C_col_tail`
(`echoColMajorantG_tail_integral_bound`, M011.j).  Summing over `k` via the
lattice shift `j = k − ℓ` (enlarged to all of `LatticeVec d`), the amplitude
`|k|/|ℓ| ≤ |j| + 1` and the exp-beats-poly absorption of `|j| + 1` into half the
Gevrey rate give the finite Euclidean tail `echoLatConstD (c·λ_∞/4) s`. -/
theorem echo_col_bound (P : LDParameters d) {s c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hs : 1 / 3 < s) (hs1 : s ≤ 1) (ha' : P.a < (3 * s - 1) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 ≤ τ → ∀ ℓ : Lat d,
      echoColSum P s c τ ℓ ≤ ENNReal.ofReal C := by
  have hlamInf : 0 < P.lamInf := lt_trans P.hlam2 P.hlam2inf
  have hs0 : 0 < s := by linarith
  -- M011.j: per-mode `τ`-uniform far-tail integral bound.
  obtain ⟨C_col_tail, hCtail0, hCtail⟩ :=
    echoColMajorantG_tail_integral_bound P hc hs1 ha'
  set γ : ℝ := c * P.lamInf / 2 with hγ_def
  have hγ : 0 < γ := by rw [hγ_def]; have := mul_pos hc hlamInf; linarith
  have hγ2 : 0 < γ / 2 := by linarith
  -- exp-beats-poly absorption of the first-moment polynomial into half the rate.
  obtain ⟨C₁, hC₁pos, hb⟩ :=
    GevreyScalarInequalities.self_le_const_mul_exp_rpow (β := γ / 2) (s := s) hγ2 hs0
  set C_g : ℝ := C₁ + 2 with hCg_def
  have hCtailCg_nn : 0 ≤ C_col_tail * C_g := mul_nonneg hCtail0 (by rw [hCg_def]; linarith)
  have hCg : ∀ m : LatticeVec d,
      latMag m + 1 ≤ C_g * Real.exp ((γ / 2) * latMag m ^ s) := by
    intro m
    set w : ℝ := latMag m with hw
    have hw0 : (0 : ℝ) ≤ w := latMag_nonneg m
    have hws : (0 : ℝ) ≤ w ^ s := Real.rpow_nonneg hw0 s
    have hE1 : (1 : ℝ) ≤ Real.exp ((γ / 2) * w ^ s) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hγ2.le hws)
    have hEpos : (0 : ℝ) < Real.exp ((γ / 2) * w ^ s) := Real.exp_pos _
    rw [hCg_def]
    rcases lt_or_ge w 1 with hlt | hle
    · nlinarith [hE1, hC₁pos, hw0, hlt,
        mul_nonneg (by linarith [hC₁pos] : (0 : ℝ) ≤ C₁ + 2)
          (by linarith [hE1] : (0 : ℝ) ≤ Real.exp ((γ / 2) * w ^ s) - 1)]
    · nlinarith [hb w hle, hE1, hC₁pos, hEpos]
  refine ⟨C_col_tail * C_g * echoLatConstD (d := d) (γ / 2) s, ?_, ?_⟩
  · exact mul_nonneg hCtailCg_nn (echoLatConstD_nonneg _ _)
  · intro τ hτ0 ℓ
    have hℓ1 : (1 : ℝ) ≤ rmag (kvec ℓ) := one_le_rmag_kvec ℓ
    have hℓpos : (0 : ℝ) < rmag (kvec ℓ) := lt_of_lt_of_le one_pos hℓ1
    -- The `ℓ`-shift `k ↦ k − ℓ` is injective `Lat d → LatticeVec d`.
    have hinj : Function.Injective (fun k : Lat d => (k.val - ℓ.val : LatticeVec d)) := by
      intro a b hab
      apply Subtype.ext
      funext i
      have h2 : a.val i - ℓ.val i = b.val i - ℓ.val i := by
        have := congrFun hab i
        simpa only [Pi.sub_apply] using this
      omega
    -- Per-mode `ℝ≥0∞` bound: bridge (M011.g) ∘ far-tail integral bound (M011.j) ∘ amplitude triangle.
    have hperk : ∀ k : Lat d,
        (∫⁻ t in Set.Ici (2 * τ), kernelE (Sch P s c) t τ k ℓ)
          ≤ ENNReal.ofReal (C_col_tail * (latMag (k.val - ℓ.val) + 1)
              * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s)) := by
      intro k
      obtain ⟨hint, hbnd⟩ := hCtail τ hτ0 k ℓ
      refine le_trans (kernelE_colG_setLIntegral_le_ofReal P hc hτ0 k ℓ hint) ?_
      apply ENNReal.ofReal_le_ofReal
      refine le_trans hbnd ?_
      have hEnn : (0 : ℝ) ≤ Real.exp (-γ * latMag (k.val - ℓ.val) ^ s) := (Real.exp_pos _).le
      have hamp : rmag (kvec k) / rmag (kvec ℓ) ≤ latMag (k.val - ℓ.val) + 1 := by
        have htri : rmag (kvec k) ≤ latMag (k.val - ℓ.val) + rmag (kvec ℓ) := by
          rw [latMag_sub_eq_rmag_kvec_sub]
          calc rmag (kvec k) = rmag (kvec k - kvec ℓ + kvec ℓ) := by rw [sub_add_cancel]
            _ ≤ rmag (kvec k - kvec ℓ) + rmag (kvec ℓ) := rmag_add_le _ _
        have hlm0 : (0 : ℝ) ≤ latMag (k.val - ℓ.val) := latMag_nonneg _
        rw [div_le_iff₀ hℓpos]
        nlinarith [htri, hℓ1, hlm0,
          mul_nonneg hlm0 (by linarith [hℓ1] : (0 : ℝ) ≤ rmag (kvec ℓ) - 1)]
      calc rmag (kvec k) / rmag (kvec ℓ) * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s) * C_col_tail
          = C_col_tail * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s)
              * (rmag (kvec k) / rmag (kvec ℓ)) := by ring
        _ ≤ C_col_tail * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s)
              * (latMag (k.val - ℓ.val) + 1) :=
            mul_le_mul_of_nonneg_left hamp (mul_nonneg hCtail0 hEnn)
        _ = C_col_tail * (latMag (k.val - ℓ.val) + 1)
              * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s) := by ring
    -- Assemble the `k`-sum: enlarge to `LatticeVec d`, absorb the polynomial, close with the tail.
    unfold echoColSum
    calc (∑' k : Lat d, ∫⁻ t in Set.Ici (2 * τ), kernelE (Sch P s c) t τ k ℓ)
        ≤ ∑' k : Lat d, ENNReal.ofReal (C_col_tail * (latMag (k.val - ℓ.val) + 1)
              * Real.exp (-γ * latMag (k.val - ℓ.val) ^ s)) :=
          ENNReal.tsum_le_tsum hperk
      _ ≤ ∑' m : LatticeVec d, ENNReal.ofReal (C_col_tail * (latMag m + 1)
              * Real.exp (-γ * latMag m ^ s)) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun m => ENNReal.ofReal (C_col_tail * (latMag m + 1)
              * Real.exp (-γ * latMag m ^ s)))
      _ ≤ ∑' m : LatticeVec d, ENNReal.ofReal (C_col_tail * C_g
              * Real.exp (-(γ / 2) * latMag m ^ s)) := by
          refine ENNReal.tsum_le_tsum (fun m => ENNReal.ofReal_le_ofReal ?_)
          have hw := hCg m
          have hEcomb : Real.exp ((γ / 2) * latMag m ^ s) * Real.exp (-γ * latMag m ^ s)
              = Real.exp (-(γ / 2) * latMag m ^ s) := by
            rw [← Real.exp_add]; congr 1; ring
          calc C_col_tail * (latMag m + 1) * Real.exp (-γ * latMag m ^ s)
              ≤ C_col_tail * (C_g * Real.exp ((γ / 2) * latMag m ^ s))
                  * Real.exp (-γ * latMag m ^ s) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_left hw hCtail0
            _ = C_col_tail * C_g
                  * (Real.exp ((γ / 2) * latMag m ^ s) * Real.exp (-γ * latMag m ^ s)) := by ring
            _ = C_col_tail * C_g * Real.exp (-(γ / 2) * latMag m ^ s) := by rw [hEcomb]
      _ = ENNReal.ofReal (C_col_tail * C_g * echoLatConstD (d := d) (γ / 2) s) :=
          echo_regionO_tsum hγ hs0 hs1 hCtailCg_nn

end LandauDamping.Echo
