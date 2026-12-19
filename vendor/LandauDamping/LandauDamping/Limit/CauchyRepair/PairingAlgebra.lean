import LandauDamping.Limit.CauchyRepair.Pairing

/-!
# The coefficient pairing is additive where it is finite

`Limit.coeffPairing` is a `tsum` of Bochner integrals, so it has **two** junk branches and its
additivity in either slot is not formal: `∑'_k ∫ conj(a)·(b + c)` splits into two only when each
half converges. Layer H-D needs exactly that split, because the right-hand side of the profile
difference equation (`Limit.unreg_diff_hasDerivAt`) is a **four**-term combination of shear
products and the Grönwall pairs `⟨∇⟩^{q_0}h` against it term by term — three terms through
Cauchy–Schwarz and the fourth, the top-order transport term, through the exact cancellation
`eq:P15a-exact-cancel`.

## Why the `L²` class and not integrability licences

The route taken here needs **no** integrability hypothesis: `Pairing.lean` already identifies
`coeffPairing` with the `L²(coeffMeasure d d)` inner product of the two representatives, and an
inner product is additive unconditionally. So each finiteness hypothesis below is the standing
`weightedCoeffSq … ≠ ⊤` that every `Limit/` statement carries, and nothing else — the split is
paid for by membership in `L²`, once, rather than by a per-term integrability licence.

This is also why `CauchyRepair/Finiteness.lean` had to come first: the four terms of the difference
equation are shear products, and it is their `weightedCoeffSq … ≠ ⊤` that puts them in `L²`.

## What is here

* `sobolevMulCoeff` is `ℂ`-linear and moves the Sobolev weight between the field and the
  functional: `weightedCoeffSq_zero_sobolevMulCoeff`, `sobolevMulCoeff_add`/`_sub`/`_neg`.
* `memLp_two_of_weightedCoeffSq_zero_ne_top` and `coeffPairing_eq_inner` — the `L²` bridge, hoisted
  out of `abs_re_coeffPairing_le`'s proof so that additivity can reuse it.
* `re_coeffPairing_sobolev_neg_sub_three` — the four-term split, in the exact shape the difference
  equation has, taken directly in real parts.
* `abs_re_coeffPairing_sobolev_le` and `abs_re_coeffPairing_sobolev_zero_le` — Cauchy–Schwarz with
  the Sobolev weight already moved onto the norms, in the two shapes Layer H-D uses (both slots
  weighted, and the commutator slot unweighted).

## Nothing here is Landau-damping-specific

Only coefficient fields, `coeffMeasure` and the Sobolev symbol appear: no field, no potential, no
profile. Belongs with `Pairing.lean` in the `PROM-P15a-shear` promotion batch.

## Interval and regime

No `t`, no field, no profile; every `d`, every real order `q`, every coefficient field with
a.e.-strongly measurable uncurried form and finite weighted coefficient square.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-B/H-D): helpers with no source label of
their own — the algebra the blueprint's item 43 assumes silently when it writes
"item 34 then item 31" for each of four terms. Register entry `PROM-P15a-shear`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The Sobolev symbol as a multiplier: measurability and linearity -/

/-- The uncurried Sobolev symbol `⟨k,η⟩^{q}` is measurable on `coeffMeasure d d`. The lattice
factor of `CoeffIndex d d` is countable and discrete, so `measurable_from_prod_countable_right`
reduces this to the landed per-`k` measurability `measurable_sobolevWeight`. -/
theorem measurable_sobolevWeight_uncurry (q : ℝ) :
    Measurable fun p : CoeffIndex d d => ((sobolevWeight q p.1 p.2 : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp
    (measurable_from_prod_countable_right fun k => measurable_sobolevWeight q k)

/-- Multiplying by the Sobolev symbol preserves a.e.-strong measurability on `coeffMeasure`. -/
theorem aestronglyMeasurable_sobolevMulCoeff (q : ℝ) (g : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry g) (coeffMeasure d d)) :
    AEStronglyMeasurable (mixedCoeffUncurry (sobolevMulCoeff q g)) (coeffMeasure d d) := by
  have h : mixedCoeffUncurry (sobolevMulCoeff q g)
      = fun p : CoeffIndex d d =>
          ((sobolevWeight q p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry g p := by
    funext p
    rw [mixedCoeffUncurry_apply, sobolevMulCoeff_apply, sobolevWeight_apply,
      mixedCoeffUncurry_apply]
  rw [h]
  exact (measurable_sobolevWeight_uncurry q).aestronglyMeasurable.mul hm

@[simp]
theorem sobolevMulCoeff_add (q : ℝ) (a b : MixedCoeffField d d) :
    sobolevMulCoeff q (a + b) = sobolevMulCoeff q a + sobolevMulCoeff q b := by
  funext k η
  simp only [sobolevMulCoeff_apply, Pi.add_apply]
  ring

@[simp]
theorem sobolevMulCoeff_neg (q : ℝ) (a : MixedCoeffField d d) :
    sobolevMulCoeff q (-a) = -sobolevMulCoeff q a := by
  funext k η
  simp only [sobolevMulCoeff_apply, Pi.neg_apply]
  ring

@[simp]
theorem sobolevMulCoeff_sub (q : ℝ) (a b : MixedCoeffField d d) :
    sobolevMulCoeff q (a - b) = sobolevMulCoeff q a - sobolevMulCoeff q b := by
  funext k η
  simp only [sobolevMulCoeff_apply, Pi.sub_apply]
  ring

/-- **The weight moves from the field into the functional.** The `weightedCoeffSq` form of
`sobolevNormQ_zero_sobolevMulCoeff`, which is what the finiteness hypotheses need: a field is in
`L²` after multiplication by `⟨k,η⟩^{q}` exactly when it has finite `H^{q}` functional. -/
theorem weightedCoeffSq_zero_sobolevMulCoeff (q : ℝ) (g : MixedCoeffField d d) :
    weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry (sobolevMulCoeff q g))
      = weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry g) := by
  rw [weightedCoeffSq, weightedCoeffSq]
  refine tsum_congr fun k => lintegral_congr fun η => ?_
  have hnorm : ‖mixedCoeffUncurry (sobolevMulCoeff q g) (k, η)‖ₑ
      = ENNReal.ofReal (sobolevWeight q k η) * ‖g k η‖ₑ := by
    rw [mixedCoeffUncurry_apply, sobolevMulCoeff_apply, enorm_mul,
      Nonlinear.enorm_ofReal_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) q),
      sobolevWeight_apply]
  rw [hnorm, sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_pow, one_mul,
    mixedCoeffUncurry_apply, mul_pow]

/-! ## The `L²` bridge, hoisted -/

/-- A coefficient field with a.e.-strongly measurable uncurried form and finite **unweighted**
coefficient square is in `L²(coeffMeasure d d)`. Hoisted out of `abs_re_coeffPairing_le`'s proof so
that the additivity statements below can reuse it. -/
theorem memLp_two_of_weightedCoeffSq_zero_ne_top {a : MixedCoeffField d d}
    (hma : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfa : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry a) ≠ ⊤) :
    MemLp (mixedCoeffUncurry a) 2 (coeffMeasure d d) := by
  have hunw : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry a)
      = ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖mixedCoeffUncurry a (k, η)‖ₑ ^ 2 := by
    rw [weightedCoeffSq]
    refine tsum_congr fun k => lintegral_congr fun η => ?_
    rw [sobolevWeight_apply, Real.rpow_zero, ENNReal.ofReal_one, one_pow, one_mul]
  exact memLp_coeffMeasure_of_tsum_lintegral_lt_top hma (by rw [← hunw]; exact hfa)

/-- **The pairing is the `L²` inner product of the two representatives.** The `hpair` step of
`abs_re_coeffPairing_le`, named: `coeffL2_inner_eq_tsum_integral` identifies the `Lp` inner product
with the displayed `∑'_k ∫_η`, and `ae_slice_of_ae_coeffMeasure` supplies the fibrewise a.e.
identification of each representative. -/
theorem coeffPairing_eq_inner {a b : MixedCoeffField d d}
    (hMa : MemLp (mixedCoeffUncurry a) 2 (coeffMeasure d d))
    (hMb : MemLp (mixedCoeffUncurry b) 2 (coeffMeasure d d)) :
    coeffPairing a b
      = ⟪hMa.toLp (mixedCoeffUncurry a), hMb.toLp (mixedCoeffUncurry b)⟫_ℂ := by
  rw [coeffPairing, coeffL2_inner_eq_tsum_integral]
  refine tsum_congr fun k => ?_
  have hAae : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ((hMa.toLp (mixedCoeffUncurry a) : CoeffL2 d d) : CoeffIndex d d → ℂ) (k, η)
        = mixedCoeffUncurry a (k, η) :=
    ae_slice_of_ae_coeffMeasure (MemLp.coeFn_toLp hMa) k
  have hBae : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ((hMb.toLp (mixedCoeffUncurry b) : CoeffL2 d d) : CoeffIndex d d → ℂ) (k, η)
        = mixedCoeffUncurry b (k, η) :=
    ae_slice_of_ae_coeffMeasure (MemLp.coeFn_toLp hMb) k
  refine integral_congr_ae ?_
  filter_upwards [hAae, hBae] with η h1 h2
  rw [h1, h2, mixedCoeffUncurry_apply, mixedCoeffUncurry_apply]

/-! ## Additivity in the second slot -/

theorem mixedCoeffUncurry_sub (a b : MixedCoeffField d d) :
    mixedCoeffUncurry (a - b) = mixedCoeffUncurry a - mixedCoeffUncurry b := by
  funext p
  rfl

theorem mixedCoeffUncurry_add (a b : MixedCoeffField d d) :
    mixedCoeffUncurry (a + b) = mixedCoeffUncurry a + mixedCoeffUncurry b := by
  funext p
  rfl

theorem mixedCoeffUncurry_neg (a : MixedCoeffField d d) :
    mixedCoeffUncurry (-a) = -mixedCoeffUncurry a := by
  funext p
  rfl

/-- `L²(coeffMeasure d d)` is closed under subtraction of coefficient fields. -/
theorem memLp_coeff_sub {u v : MixedCoeffField d d}
    (hMu : MemLp (mixedCoeffUncurry u) 2 (coeffMeasure d d))
    (hMv : MemLp (mixedCoeffUncurry v) 2 (coeffMeasure d d)) :
    MemLp (mixedCoeffUncurry (u - v)) 2 (coeffMeasure d d) := by
  rw [mixedCoeffUncurry_sub]
  exact hMu.sub hMv

/-- `L²(coeffMeasure d d)` is closed under addition of coefficient fields. -/
theorem memLp_coeff_add {u v : MixedCoeffField d d}
    (hMu : MemLp (mixedCoeffUncurry u) 2 (coeffMeasure d d))
    (hMv : MemLp (mixedCoeffUncurry v) 2 (coeffMeasure d d)) :
    MemLp (mixedCoeffUncurry (u + v)) 2 (coeffMeasure d d) := by
  rw [mixedCoeffUncurry_add]
  exact hMu.add hMv

/-- The coefficient pairing is additive in its second slot once all three fields are represented
in `L²`.  This is the safe replacement for distributing the defining total `tsum` directly. -/
theorem coeffPairing_add_right_l2 {a u v : MixedCoeffField d d}
    (hMa : MemLp (mixedCoeffUncurry a) 2 (coeffMeasure d d))
    (hMu : MemLp (mixedCoeffUncurry u) 2 (coeffMeasure d d))
    (hMv : MemLp (mixedCoeffUncurry v) 2 (coeffMeasure d d)) :
    coeffPairing a (u + v) = coeffPairing a u + coeffPairing a v := by
  have hfun : mixedCoeffUncurry (u + v) =
      mixedCoeffUncurry u + mixedCoeffUncurry v := mixedCoeffUncurry_add u v
  have hMuv : MemLp (mixedCoeffUncurry (u + v)) 2 (coeffMeasure d d) :=
    memLp_coeff_add hMu hMv
  have hLp : hMuv.toLp (mixedCoeffUncurry (u + v)) =
      hMu.toLp (mixedCoeffUncurry u) + hMv.toLp (mixedCoeffUncurry v) :=
    calc
      hMuv.toLp (mixedCoeffUncurry (u + v)) =
          (hMu.add hMv).toLp (mixedCoeffUncurry u + mixedCoeffUncurry v) :=
        (MemLp.toLp_eq_toLp_iff hMuv (hMu.add hMv)).2
          (Filter.Eventually.of_forall fun p => congrFun hfun p)
      _ = hMu.toLp (mixedCoeffUncurry u) + hMv.toLp (mixedCoeffUncurry v) :=
        MemLp.toLp_add hMu hMv
  rw [coeffPairing_eq_inner hMa hMuv, coeffPairing_eq_inner hMa hMu,
    coeffPairing_eq_inner hMa hMv, hLp, inner_add_right]

/-- `L²(coeffMeasure d d)` is closed under negation of coefficient fields. -/
theorem memLp_coeff_neg {u : MixedCoeffField d d}
    (hMu : MemLp (mixedCoeffUncurry u) 2 (coeffMeasure d d)) :
    MemLp (mixedCoeffUncurry (-u)) 2 (coeffMeasure d d) := by
  rw [mixedCoeffUncurry_neg]
  exact hMu.neg

/-- **The pairing is subtractive in its second slot**, for fields in `L²`. The `tsum` of Bochner
integrals does not split on its own; the `Lp` inner product does, unconditionally, which is why
membership in `L²` is the only hypothesis. -/
theorem coeffPairing_sub_right {a u v : MixedCoeffField d d}
    (hMa : MemLp (mixedCoeffUncurry a) 2 (coeffMeasure d d))
    (hMu : MemLp (mixedCoeffUncurry u) 2 (coeffMeasure d d))
    (hMv : MemLp (mixedCoeffUncurry v) 2 (coeffMeasure d d)) :
    coeffPairing a (u - v) = coeffPairing a u - coeffPairing a v := by
  have hfun : mixedCoeffUncurry (u - v)
      = mixedCoeffUncurry u - mixedCoeffUncurry v := mixedCoeffUncurry_sub u v
  have hMuv : MemLp (mixedCoeffUncurry (u - v)) 2 (coeffMeasure d d) := memLp_coeff_sub hMu hMv
  have hLp : hMuv.toLp (mixedCoeffUncurry (u - v))
      = hMu.toLp (mixedCoeffUncurry u) - hMv.toLp (mixedCoeffUncurry v) :=
    calc hMuv.toLp (mixedCoeffUncurry (u - v))
        = (hMu.sub hMv).toLp (mixedCoeffUncurry u - mixedCoeffUncurry v) :=
          (MemLp.toLp_eq_toLp_iff hMuv (hMu.sub hMv)).2
            (Filter.Eventually.of_forall fun p => congrFun hfun p)
      _ = hMu.toLp (mixedCoeffUncurry u) - hMv.toLp (mixedCoeffUncurry v) :=
          MemLp.toLp_sub hMu hMv
  rw [coeffPairing_eq_inner hMa hMuv, coeffPairing_eq_inner hMa hMu,
    coeffPairing_eq_inner hMa hMv, hLp, inner_sub_right]

/-- **The pairing is odd in its second slot**, for fields in `L²`. -/
theorem coeffPairing_neg_right {a u : MixedCoeffField d d}
    (hMa : MemLp (mixedCoeffUncurry a) 2 (coeffMeasure d d))
    (hMu : MemLp (mixedCoeffUncurry u) 2 (coeffMeasure d d)) :
    coeffPairing a (-u) = -coeffPairing a u := by
  have hfun : mixedCoeffUncurry (-u) = -mixedCoeffUncurry u := mixedCoeffUncurry_neg u
  have hMnu : MemLp (mixedCoeffUncurry (-u)) 2 (coeffMeasure d d) := memLp_coeff_neg hMu
  have hLp : hMnu.toLp (mixedCoeffUncurry (-u)) = -hMu.toLp (mixedCoeffUncurry u) :=
    calc hMnu.toLp (mixedCoeffUncurry (-u))
        = hMu.neg.toLp (-mixedCoeffUncurry u) :=
          (MemLp.toLp_eq_toLp_iff hMnu hMu.neg).2
            (Filter.Eventually.of_forall fun p => congrFun hfun p)
      _ = -hMu.toLp (mixedCoeffUncurry u) := MemLp.toLp_neg hMu
  rw [coeffPairing_eq_inner hMa hMnu, coeffPairing_eq_inner hMa hMu, hLp, inner_neg_right]

/-- The weighted field is in `L²` exactly when the functional at that order is finite. -/
theorem memLp_two_sobolevMulCoeff (q : ℝ) {z : MixedCoeffField d d}
    (hmz : AEStronglyMeasurable (mixedCoeffUncurry z) (coeffMeasure d d))
    (hfz : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry z) ≠ ⊤) :
    MemLp (mixedCoeffUncurry (sobolevMulCoeff q z)) 2 (coeffMeasure d d) := by
  refine memLp_two_of_weightedCoeffSq_zero_ne_top
    (aestronglyMeasurable_sobolevMulCoeff q z hmz) ?_
  rw [weightedCoeffSq_zero_sobolevMulCoeff]
  exact hfz

/-! ## The four-term split -/

/-- **The split the profile difference equation needs**, in real parts:

    Re⟪⟨∇⟩^{q}x, ⟨∇⟩^{q}(−A − B − C − D)⟫
      = −Re⟪⟨∇⟩^{q}x, ⟨∇⟩^{q}A⟫ − Re⟪…B⟫ − Re⟪…C⟫ − Re⟪…D⟫ .

Exactly four terms because `Limit.unreg_diff_hasDerivAt`'s right-hand side has three and its
transport term splits into two under `Limit.shearDot_dtMoment_split` (the top-order shear and one
lower moment).

Every hypothesis is the standing pair "a.e.-strongly measurable uncurried form, finite `H^{q}`
functional". No integrability licence: the five fields are in `L²(coeffMeasure d d)`, where the
inner product is additive for free.

Faithfulness: exact (helper; no source label). -/
theorem re_coeffPairing_sobolev_neg_sub_three (q : ℝ) (x A B C D : MixedCoeffField d d)
    (hmx : AEStronglyMeasurable (mixedCoeffUncurry x) (coeffMeasure d d))
    (hmA : AEStronglyMeasurable (mixedCoeffUncurry A) (coeffMeasure d d))
    (hmB : AEStronglyMeasurable (mixedCoeffUncurry B) (coeffMeasure d d))
    (hmC : AEStronglyMeasurable (mixedCoeffUncurry C) (coeffMeasure d d))
    (hmD : AEStronglyMeasurable (mixedCoeffUncurry D) (coeffMeasure d d))
    (hfx : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry x) ≠ ⊤)
    (hfA : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry A) ≠ ⊤)
    (hfB : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry B) ≠ ⊤)
    (hfC : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry C) ≠ ⊤)
    (hfD : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry D) ≠ ⊤) :
    (coeffPairing (sobolevMulCoeff q x) (sobolevMulCoeff q (-A - B - C - D))).re
      = -(coeffPairing (sobolevMulCoeff q x) (sobolevMulCoeff q A)).re
        - (coeffPairing (sobolevMulCoeff q x) (sobolevMulCoeff q B)).re
        - (coeffPairing (sobolevMulCoeff q x) (sobolevMulCoeff q C)).re
        - (coeffPairing (sobolevMulCoeff q x) (sobolevMulCoeff q D)).re := by
  classical
  have hMx := memLp_two_sobolevMulCoeff q hmx hfx
  have hMA := memLp_two_sobolevMulCoeff q hmA hfA
  have hMB := memLp_two_sobolevMulCoeff q hmB hfB
  have hMC := memLp_two_sobolevMulCoeff q hmC hfC
  have hMD := memLp_two_sobolevMulCoeff q hmD hfD
  -- the weight is linear, so the combination distributes at the field level
  have hsplit : sobolevMulCoeff q (-A - B - C - D)
      = -sobolevMulCoeff q A - sobolevMulCoeff q B - sobolevMulCoeff q C
        - sobolevMulCoeff q D := by
    simp only [sobolevMulCoeff_sub, sobolevMulCoeff_neg]
  -- the three partial combinations are in `L²`
  have h1 := memLp_coeff_neg hMA
  have h2 := memLp_coeff_sub h1 hMB
  have h3 := memLp_coeff_sub h2 hMC
  rw [hsplit, coeffPairing_sub_right hMx h3 hMD, coeffPairing_sub_right hMx h2 hMC,
    coeffPairing_sub_right hMx h1 hMB, coeffPairing_neg_right hMx hMA]
  simp only [Complex.sub_re, Complex.neg_re]

/-! ## Cauchy–Schwarz, with the weight already moved -/

/-- **Cauchy–Schwarz at the Sobolev order**:

    |Re⟪⟨∇⟩^{q}a, ⟨∇⟩^{q}b⟫| ≤ ‖a‖_{H^{q}}·‖b‖_{H^{q}} .

`abs_re_coeffPairing_le` with `sobolevNormQ_zero_sobolevMulCoeff` applied on both sides — the shape
every Cauchy–Schwarz in Layer H-D uses.

Faithfulness: exact (helper; no source label). -/
theorem abs_re_coeffPairing_sobolev_le (q : ℝ) (a b : MixedCoeffField d d)
    (hma : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hmb : AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d))
    (hfa : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤)
    (hfb : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry b) ≠ ⊤) :
    |(coeffPairing (sobolevMulCoeff q a) (sobolevMulCoeff q b)).re|
      ≤ sobolevNormQ q (mixedCoeffUncurry a) * sobolevNormQ q (mixedCoeffUncurry b) := by
  have h := abs_re_coeffPairing_le (sobolevMulCoeff q a) (sobolevMulCoeff q b)
    (aestronglyMeasurable_sobolevMulCoeff q a hma)
    (aestronglyMeasurable_sobolevMulCoeff q b hmb)
    (by rw [weightedCoeffSq_zero_sobolevMulCoeff]; exact hfa)
    (by rw [weightedCoeffSq_zero_sobolevMulCoeff]; exact hfb)
  rwa [sobolevNormQ_zero_sobolevMulCoeff, sobolevNormQ_zero_sobolevMulCoeff] at h

/-- **Cauchy–Schwarz with only the first slot weighted**:

    |Re⟪⟨∇⟩^{q}a, c⟫| ≤ ‖a‖_{H^{q}}·‖c‖_{L²} .

The shape the exact cancellation produces: `eq:P15a-exact-cancel` replaces the top-order transport
pairing by a pairing against `commCoeff q t E g`, whose estimate
(`commCoeff_sobolevNormQ_le`) is at the **unweighted** order `0` — the weight difference already
sitting inside `commCoeff`.

Faithfulness: exact (helper; no source label). -/
theorem abs_re_coeffPairing_sobolev_zero_le (q : ℝ) (a c : MixedCoeffField d d)
    (hma : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hmc : AEStronglyMeasurable (mixedCoeffUncurry c) (coeffMeasure d d))
    (hfa : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤)
    (hfc : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry c) ≠ ⊤) :
    |(coeffPairing (sobolevMulCoeff q a) c).re|
      ≤ sobolevNormQ q (mixedCoeffUncurry a) * sobolevNormQ 0 (mixedCoeffUncurry c) := by
  have h := abs_re_coeffPairing_le (sobolevMulCoeff q a) c
    (aestronglyMeasurable_sobolevMulCoeff q a hma) hmc
    (by rw [weightedCoeffSq_zero_sobolevMulCoeff]; exact hfa) hfc
  rwa [sobolevNormQ_zero_sobolevMulCoeff] at h

end

end Limit

end LandauDamping
