import LandauDamping.Limit.GlobalData.QuadEnvelope

/-!
# P22 moment-cancellation Layer E, part 3 — `Limit.ShearCancelLicence` discharged

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7; the `hCancel` field of
`Limit.RegQuadLicence`.)

P21's Bβ5 (`Limit.re_inner_symbolB_shear_eq_re_inner_comm`) is the exact cancellation that
`eq:P08-decomp` runs on, and it carries nine analytic hypotheses, bundled as
`Limit.ShearCancelLicence`. Until this module its **only** inhabitant was a vanishing field
coefficient (`Limit.shearCancelLicence_of_field_eq_zero`). Here all nine are proved at the
regularized field `Limit.fieldCoeff ε W c t` and a Gevrey-bounded datum, which is what
`MATH-P22-quad-pairing-licences` asks for.

## Which mechanism pays for which field

* `hconj` — **hypothesis**: `MATH-P08-Wreal`/`MATH-P08-conjsym-open`, discharged one level up by
  `Limit.fieldCoeff_conj`.
* `h1`, `h2` — `Π_ε`'s finite mode support: a finitely supported family is summable.
* `hmeas` — `Limit.aestronglyMeasurable_shearPairingIntegrand`.
* `hint`, `hIA` — finite mode support again, plus the stretched-exponential fibre majorant below.
* `habs` — the majorant **factorizes** as `(field row at ℓ)·(fibre integral at k)`, and a product
  of two summable nonnegative families is summable on the product (`Summable.mul_of_nonneg`).
* `hIC`, `hSC` — the landed `Limit.exists_norm_gevreyMul_mul_commCoeff_exp_le` and
  `Limit.summable_norm_integral_comm_pairing`.

Only `hconj` is not a theorem here, and it is a **pre-existing** registered licence, not a new one.

## The one estimate this module proves

    ‖conj(𝖡ĝ(k,η))·Σ_j Ê(ℓ)_j p_j(k,η) 𝖡ĝ(k−ℓ,η−tℓ)‖
      ≤ (Σ_j‖Ê(ℓ)_j‖)·C·e^{−λ'⟨k,η⟩^{P.s}} ,

i.e. the `(k, ℓ)`-integrand of the sheared pairing, majorized in the **outer** frequency alone.
The streaming symbol's `⟨k,η⟩` is absorbed by raising the Sobolev order of the outer carrier by
one (`mixedBracket_mul_norm_gevreyMul`), and the *shifted* carrier is bounded by its own constant.
That is far too lossy for `eq:P08-main` — it discards every region gain — and exactly right for
these qualitative statements.

## Interval and regime

Every `d`, every `P`, every `ε > 0`, every real `t` (**no sign condition**), every potential with
`ass:P08-W` at `γ_W ≥ 0`, every datum carrying a Gevrey envelope at **every** radius at the
exponent `P.s` (`Limit.GevBoundEveryRadius`), and every density field square-summable off the zero
mode.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `lem:P08-drift` (the REAL-PART form,
i.e. clause (i)'s content, not clause (ii)'s) — the analytic
hypotheses its proof uses silently under `ass:P08-S`/`ass:P08-R`. No displayed equation of the
source corresponds to a declaration here.

## Main declarations

* `mixedBracket_mul_norm_gevreyMul` -- the order shift by one.
* `exists_norm_shearPairingIntegrand_exp_le` -- the pointwise majorant, factorized in `ℓ`.
* `integrable_shearPairingIntegrand_of_gevBound`, `lintegral_enorm_shearPairingIntegrand_ne_top`.
* `summable_norm_shearPairing_of_gevBound` -- the `habs` field.
* `shearCancelLicence_of_gevBound` -- all nine fields, at the regularized field.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The Sobolev order shift by one -/

/-- **One power of the mixed bracket is one Sobolev order.**

    ⟨k,η⟩·‖gevreyMul P t r ŵ(k,η)‖ = ‖gevreyMul P t (r+1) ŵ(k,η)‖ .

`CylinderFourier.norm_gevreyMul` twice and `Limit.sobolevGevreyWeight_order_shift` at
`(r+1) − r = 1`. This is what lets the streaming symbol's `⟨k,η⟩` be paid for by the envelope at
one order higher rather than by a polynomial-absorption constant.

Regime: every `d`, `P`, real `t` and `r`, every field, every `(k, η)`.
Faithfulness: exact (helper; no source label). -/
theorem mixedBracket_mul_norm_gevreyMul (P : LDParameters d) (t r : ℝ)
    (w : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η * ‖gevreyMul P t r w k η‖ = ‖gevreyMul P t (r + 1) w k η‖ := by
  rw [norm_gevreyMul, norm_gevreyMul,
    sobolevGevreyWeight_order_shift (r + 1) r (lam P t) P.s k η,
    show r + 1 - r = (1 : ℝ) by ring, Real.rpow_one]
  ring

/-! ## The pointwise majorant of the `(k, ℓ)`-integrand -/

/-- **The `(k, ℓ)`-integrand of the sheared pairing has a stretched-exponential majorant in the
outer frequency, with the `ℓ`-dependence exactly the field row `Σ_j‖Ê(ℓ)_j‖`.**

That factorization is what makes the `habs` field of `Limit.ShearCancelLicence` a product of two
one-variable summable families rather than a genuine two-dimensional estimate.

Regime: every `d`, `P`, real `t`, every field row `E`, every datum with an every-radius Gevrey
envelope at `P.s`; the margin `λ'` is a free parameter, not a radius read off the datum.
Faithfulness: exact (helper; no source label). -/
theorem exists_norm_shearPairingIntegrand_exp_le (P : LDParameters d) {lam' : ℝ}
    (hlam' : 0 < lam') (t : ℝ) (E : LatticeVec d → Fin d → ℂ) {g : MixedCoeffField d d}
    (hg : GevBoundEveryRadius P.s g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖shearPairingIntegrand t E (gevreyMul P t (P.sigma + 1) g) k l η‖
        ≤ (∑ j : Fin d, ‖E l j‖) * C
            * Real.exp (-(lam' * mixedBracket k η ^ P.s)) := by
  classical
  obtain ⟨K1, hK10, hK1⟩ := exists_norm_gevreyMul_everyRadius_exp_le P hlam' t (P.sigma + 1) hg
  obtain ⟨K2, hK20, hK2⟩ :=
    exists_norm_gevreyMul_everyRadius_exp_le P hlam' t (P.sigma + 1 + 1) hg
  have habs1 : ∀ (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t (P.sigma + 1) g k' η'‖ ≤ K1 := by
    intro k' η'
    have h := hK1 k' η'
    have hexp : Real.exp (-(lam' * mixedBracket k' η' ^ P.s)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hbr : (0 : ℝ) ≤ mixedBracket k' η' ^ P.s :=
        Real.rpow_nonneg (mixedBracket_nonneg k' η') _
      nlinarith [hlam'.le]
    nlinarith [norm_nonneg (gevreyMul P t (P.sigma + 1) g k' η')]
  refine ⟨(1 + |t|) * K1 * K2, by positivity, ?_⟩
  intro k l η
  set X : ℝ := mixedBracket k η with hXdef
  set Eexp : ℝ := Real.exp (-(lam' * X ^ P.s)) with hEexpdef
  have hEexp0 : (0 : ℝ) < Eexp := Real.exp_pos _
  have hX0 : (0 : ℝ) ≤ X := mixedBracket_nonneg k η
  have hM0 : (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  set u : MixedCoeffField d d := gevreyMul P t (P.sigma + 1) g with hudef
  -- the inner sum, bounded by the field row times the streaming symbol times the shifted carrier
  have hinner : ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * u (k - l) (η - t • latticeToEuclidean l)‖
      ≤ (∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * X * K1) := by
    have hterm : ∀ j : Fin d,
        ‖E l j * Nonlinear.dtSymbol t k η j * u (k - l) (η - t • latticeToEuclidean l)‖
          ≤ ‖E l j‖ * ((1 + |t|) * X * K1) := by
      intro j
      have hdt : ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * X := norm_dtSymbol_le t k η j
      have hdt0 : (0 : ℝ) ≤ ‖Nonlinear.dtSymbol t k η j‖ := norm_nonneg _
      have hu : ‖u (k - l) (η - t • latticeToEuclidean l)‖ ≤ K1 :=
        habs1 (k - l) (η - t • latticeToEuclidean l)
      have hu0 : (0 : ℝ) ≤ ‖u (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
      have hnorm : ‖E l j * Nonlinear.dtSymbol t k η j
            * u (k - l) (η - t • latticeToEuclidean l)‖
          = ‖E l j‖ * (‖Nonlinear.dtSymbol t k η j‖
              * ‖u (k - l) (η - t • latticeToEuclidean l)‖) := by
        rw [norm_mul, norm_mul]; ring
      rw [hnorm]
      have hprod : ‖Nonlinear.dtSymbol t k η j‖
            * ‖u (k - l) (η - t • latticeToEuclidean l)‖
          ≤ (1 + |t|) * X * K1 := by
        have hXt0 : (0 : ℝ) ≤ (1 + |t|) * X := mul_nonneg ht0 hX0
        exact mul_le_mul hdt hu hu0 hXt0
      exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    calc ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
            * u (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ j : Fin d, ‖E l j * Nonlinear.dtSymbol t k η j
            * u (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖E l j‖ * ((1 + |t|) * X * K1) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * X * K1) := by rw [Finset.sum_mul]
  -- the outer carrier, with the streaming symbol's bracket absorbed by one Sobolev order
  have houter : X * ‖u k η‖ ≤ K2 * Eexp := by
    rw [hudef, hXdef, mixedBracket_mul_norm_gevreyMul P t (P.sigma + 1) g k η]
    exact hK2 k η
  have hu0 : (0 : ℝ) ≤ ‖u k η‖ := norm_nonneg _
  have hinner0 : (0 : ℝ) ≤ ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
      * u (k - l) (η - t • latticeToEuclidean l)‖ := norm_nonneg _
  rw [shearPairingIntegrand_apply, norm_mul, RCLike.norm_conj]
  calc ‖u k η‖ * ‖∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
          * u (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ‖u k η‖ * ((∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * X * K1)) :=
        mul_le_mul_of_nonneg_left hinner hu0
    _ = (∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * K1) * (X * ‖u k η‖) := by ring
    _ ≤ (∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * K1) * (K2 * Eexp) := by
        have hlead : (0 : ℝ) ≤ (∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * K1) := by positivity
        exact mul_le_mul_of_nonneg_left houter hlead
    _ = (∑ j : Fin d, ‖E l j‖) * ((1 + |t|) * K1 * K2) * Eexp := by ring

/-! ## The three consequences of the majorant -/

/-- **A single `(k, ℓ)`-integrand has finite `[0,∞]` fibre mass.**
Faithfulness: exact (helper; no source label). -/
theorem lintegral_enorm_shearPairingIntegrand_ne_top (P : LDParameters d) {C M gap : ℝ}
    (hM0 : 0 ≤ M) (hC0 : 0 ≤ C) (hgap : 0 < gap) (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : MixedCoeffField d d) (k l : LatticeVec d)
    (hb : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖shearPairingIntegrand t E u k l η‖
        ≤ M * C * Real.exp (-(gap * mixedBracket k η ^ P.s))) (hs0 : 0 < P.s) :
    (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖shearPairingIntegrand t E u k l η‖ₑ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := M * C)
      (mul_nonneg hM0 hC0) hgap hs0 k) (lintegral_mono fun η => ?_)
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (hb η)

/-- **A single `(k, ℓ)`-integrand is integrable on its velocity fibre.**
Faithfulness: exact (helper; no source label). -/
theorem integrable_shearPairingIntegrand_of_gevBound (P : LDParameters d) {C M gap : ℝ}
    (hM0 : 0 ≤ M) (hC0 : 0 ≤ C) (hgap : 0 < gap) (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : MixedCoeffField d d)
    (hum : ∀ k' : LatticeVec d,
      AEStronglyMeasurable (u k') (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k l : LatticeVec d)
    (hb : ∀ η : EuclideanSpace ℝ (Fin d),
      ‖shearPairingIntegrand t E u k l η‖
        ≤ M * C * Real.exp (-(gap * mixedBracket k η ^ P.s))) (hs0 : 0 < P.s) :
    Integrable (shearPairingIntegrand t E u k l)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨aestronglyMeasurable_shearPairingIntegrand t E u hum k l, ?_⟩
  exact lt_top_iff_ne_top.mpr
    (lintegral_enorm_shearPairingIntegrand_ne_top P hM0 hC0 hgap t E u k l hb hs0)

/-! ## The nine fields -/

/-- **`Limit.ShearCancelLicence` at the regularized field and a Gevrey-bounded datum** — P21's
Bβ5 made usable at a genuine solution.

`hconj` is the one field taken as a hypothesis; it is `MATH-P08-Wreal`'s conjugate symmetry, which
`Limit.fieldCoeff_conj` supplies from the source-level facts this repository cannot derive. Every
other field is proved here from `Π_ε`'s finite mode support and the Gevrey envelope.

Interval and regime: every `d`, every `P`, every `ε > 0`, every real `t` — **no sign condition** —
every potential with `ass:P08-W` at `γ_W ≥ 0`, every datum with an **every-radius** Gevrey envelope
at `P.s` and measurable velocity fibres, and every density field square-summable off the zero mode.

⚠ The datum hypothesis is `Limit.GevBoundEveryRadius P.s`, not a single-radius envelope at
`P.sstar`: the workhorse behind these fields is `Limit/GlobalData/ModulusSameExponent.lean`, not
the pinned `Limit.exists_sobolevGevreyWeight_gevBound_exp_le`, which is false at equal exponents
(`MATH-MAIN-same-exponent`). Its only caller, `Limit.regQuadLicence_of_gevBound`, feeds it an
`S_ε`-regularized `Limit.sepsMoment`, which has one by `Limit.gevBoundEveryRadius_sepsMoment`.

Faithfulness: exact — the nine fields are `Limit.re_inner_symbolB_shear_eq_re_inner_comm`'s own
hypotheses, discharged rather than assumed. -/
theorem shearCancelLicence_of_gevBound (P : LDParameters d) {ε C_W gamma : ℝ} (hε : 0 < ε)
    (hCW : 0 ≤ C_W) (hgam : 0 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (t : ℝ) (c : MixedCoeffField d d)
    (hρ : Summable fun l : {l : LatticeVec d // l ≠ 0} =>
      densityWeighted P (Jeps ε c) t l.1 ^ 2)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d),
      fieldCoeff ε W c t (-l) j = (starRingEnd ℂ) (fieldCoeff ε W c t l j))
    {g : MixedCoeffField d d} (hg : GevBoundEveryRadius P.s g)
    (hgm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ShearCancelLicence P t (fieldCoeff ε W c t) g := by
  classical
  have hs0 : (0 : ℝ) < P.s := by
    have h1 := P.hs_lo
    linarith
  have hgap : (0 : ℝ) < 1 := zero_lt_one
  set E : LatticeVec d → Fin d → ℂ := fieldCoeff ε W c t with hEdef
  set u : MixedCoeffField d d := gevreyMul P t (P.sigma + 1) g with hudef
  have hwu : weightMulCoeff (symbolB P t) g = u := (gevreyMul_sigma_eq P t g).symm
  have hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, E l j = 0 := fun l hl j =>
    fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j
  have hum : ∀ k' : LatticeVec d,
      AEStronglyMeasurable (u k') (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k' =>
    aestronglyMeasurable_gevreyMul P t (P.sigma + 1) g k' (hgm k')
  obtain ⟨C, hC0, hC⟩ := exists_norm_shearPairingIntegrand_exp_le P zero_lt_one t E hg
  set M : LatticeVec d → ℝ := fun l => ∑ j : Fin d, ‖E l j‖ with hMdef
  have hM0 : ∀ l : LatticeVec d, 0 ≤ M l := fun l => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMsupp : ∀ l ∉ regModes (d := d) hε, M l = 0 := by
    intro l hl
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hEsupp l hl j, norm_zero]
  -- the integrand vanishes off the finite mode support
  have hIzero : ∀ (k l : LatticeVec d), l ∉ regModes (d := d) hε →
      shearPairingIntegrand t E u k l = fun _ => (0 : ℂ) := by
    intro k l hl
    funext η
    rw [shearPairingIntegrand_apply]
    have hz : (∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
        * u (k - l) (η - t • latticeToEuclidean l)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hEsupp l hl j, zero_mul, zero_mul]
    rw [hz, mul_zero]
  have hIint : ∀ k l : LatticeVec d,
      Integrable (shearPairingIntegrand t E u k l)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun k l =>
    integrable_shearPairingIntegrand_of_gevBound P (hM0 l) hC0 hgap t E u hum k l
      (fun η => hC k l η) hs0
  have hIfin : ∀ k l : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖shearPairingIntegrand t E u k l η‖ₑ) ≠ ⊤ := fun k l =>
    lintegral_enorm_shearPairingIntegrand_ne_top P (hM0 l) hC0 hgap t E u k l
      (fun η => hC k l η) hs0
  -- the fibre integral of the majorant, as a summable real family in the outer mode
  set J : LatticeVec d → ℝ := fun k =>
    (∫⁻ η : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (C * Real.exp (-(1 * mixedBracket k η ^ P.s)))).toReal with hJdef
  have hJne : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (C * Real.exp (-(1 * mixedBracket k η ^ P.s)))) ≠ ⊤ := fun k =>
    lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) hC0 hgap hs0 k
  have hJsum : Summable J :=
    ENNReal.summable_toReal
      (tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) (C := C) hC0 hgap hs0)
  have hJ0 : ∀ k : LatticeVec d, 0 ≤ J k := fun k => ENNReal.toReal_nonneg
  refine
    { hconj := hconj
      h1 := ?_
      h2 := ?_
      hmeas := ?_
      hint := ?_
      habs := ?_
      hIA := ?_
      hIC := ?_
      hSC := ?_ }
  · -- `h1`: finite mode support
    intro k η
    refine summable_of_support_subset (regModes (d := d) hε) fun l hl => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hEsupp l hl j, zero_mul, zero_mul, zero_mul]
  · -- `h2`: finite mode support
    intro k η
    refine summable_of_support_subset (regModes (d := d) hε) fun l hl => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hEsupp l hl j, zero_mul, zero_mul, zero_mul]
  · -- `hmeas`
    intro k l
    rw [hwu]
    exact aestronglyMeasurable_shearPairingIntegrand t E u hum k l
  · -- `hint`
    intro k
    rw [hwu]
    have hzero : ∀ l ∉ regModes (d := d) hε,
        (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖shearPairingIntegrand t E u k l η‖ₑ) = 0 := by
      intro l hl
      rw [hIzero k l hl]
      simp
    rw [tsum_eq_sum hzero]
    exact ENNReal.sum_ne_top.mpr fun l _ => hIfin k l
  · -- `habs`: the majorant factorizes
    rw [hwu]
    have hbound : ∀ p : LatticeVec d × LatticeVec d,
        ‖shearPairing t E u p.1 p.2‖ ≤ J p.1 * M p.2 := by
      intro p
      have hle : ENNReal.ofReal ‖shearPairing t E u p.1 p.2‖
          ≤ ENNReal.ofReal (M p.2)
            * ∫⁻ η : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (C
                  * Real.exp (-(1 * mixedBracket p.1 η ^ P.s))) := by
        rw [ofReal_norm_eq_enorm, shearPairing_apply]
        refine le_trans (enorm_integral_le_lintegral_enorm _) ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun η => ?_
        rw [← ofReal_norm_eq_enorm,
          ← ENNReal.ofReal_mul (hM0 p.2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := hC p.1 p.2 η
        rw [← hudef] at h
        have heq : (∑ j : Fin d, ‖E p.2 j‖) * C
              * Real.exp (-(1 * mixedBracket p.1 η ^ P.s))
            = M p.2 * (C * Real.exp (-(1 * mixedBracket p.1 η ^ P.s))) := by
          simp only [hMdef]
          ring
        rw [← heq]
        exact h
      have hfin : ENNReal.ofReal (M p.2)
          * (∫⁻ η : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (C
                * Real.exp (-(1 * mixedBracket p.1 η ^ P.s)))) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hJne p.1)
      have htr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hM0 p.2)] at htr
      rw [hJdef]
      linarith [htr]
    refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) hbound ?_
    exact hJsum.mul_of_nonneg
      (summable_of_support_subset (regModes (d := d) hε) hMsupp) hJ0 hM0
  · -- `hIA`
    intro k
    rw [hwu]
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) =>
          ∑' l : LatticeVec d, shearPairingIntegrand t E u k l η)
        = fun η : EuclideanSpace ℝ (Fin d) =>
            ∑ l ∈ regModes (d := d) hε, shearPairingIntegrand t E u k l η := by
      funext η
      refine tsum_eq_sum fun l hl => ?_
      rw [hIzero k l hl]
    rw [hfun]
    exact integrable_finsetSum _ fun l _ => hIint k l
  · -- `hIC`
    intro k
    rw [hwu]
    obtain ⟨Cb, hCb0, hCb⟩ :=
      exists_norm_gevreyMul_mul_commCoeff_exp_le P hCW hgam W hW t (Jeps ε c) g hρ zero_lt_one hg
    have hmeas : AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (u k η) * commCoeffW (symbolB P t) t E g k η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable (hum k)).mul
        (aestronglyMeasurable_commCoeffW_of_support P t (regModes (d := d) hε) E hEsupp g hgm k)
    refine ⟨hmeas, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun η => ?_)
      (lt_top_iff_ne_top.mpr
        (lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) hCb0 hgap hs0 k))
    rw [← ofReal_norm_eq_enorm, norm_mul, RCLike.norm_conj]
    exact ENNReal.ofReal_le_ofReal (hCb k η)
  · -- `hSC`
    rw [hwu]
    exact (summable_norm_integral_comm_pairing P hCW hgam W hW t (Jeps ε c) g hρ zero_lt_one
      hg).of_norm

end

end Limit

end LandauDamping
