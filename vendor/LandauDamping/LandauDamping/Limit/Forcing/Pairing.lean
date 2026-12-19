import LandauDamping.Limit.Forcing.Region
import LandauDamping.Limit.CauchyRepair.MixedNorm
import LandauDamping.Limit.CauchyRepair.Pairing

/-!
# P21 Part B, branch (β) — the `[0,∞]` pairing layer

`eq:P08-main`'s left-hand side is a **signed** pairing of two coefficient fields, and its right-hand
side is a product of `ℓ²_kL²_η` norms. This module is the bridge: it moves the pairing into `[0,∞]`,
where `tsum` and `∫⁻` are total and no summability or integrability side condition is spent, bounds
it there by Cauchy–Schwarz, and supplies the one lattice-sum comparison that the low–high piece of
the majorant needs.

## The four statements, and why each is here

* `Limit.tsum_lintegral_mul_le_ennMixedL2_mul` — **Cauchy–Schwarz on the coefficient carrier, in
  `[0,∞]`.** `∑'_k ∫⁻ F·G ≤ ‖F‖_{ℓ²L²}‖G‖_{ℓ²L²}`. The landed real-valued
  `Limit.abs_re_coeffPairing_le` cannot be used for `eq:P08-main`: the majorant of the commutator
  splits into three pieces which pair against **two different** left factors (the energy carrier
  `𝖡ŵ` and the dissipation carrier `⟨∇⟩^{s/2}𝖡ŵ`), and a single application of Cauchy–Schwarz to
  the pairing as a whole cannot see that split. Splitting first requires the *absolute* pairing,
  which is what this statement bounds.
* `Limit.ofReal_abs_re_coeffPairing_le` — **the descent from the signed pairing to the absolute
  one.** `|Re⟪a,b⟫| ≤ ∑'_k ∫⁻ ‖a‖·‖b‖`, at the single cost of `habs`, the absolute convergence of
  the mode series of fibre integrals. That hypothesis is not removable: `coeffPairing` is a `tsum`
  of Bochner integrals and takes Mathlib's junk value `0` without it, so the inequality would be
  *false* rather than vacuous on the divergent branch — the same reason the landed
  `abs_re_coeffPairing_le` carries its two finiteness hypotheses.
* `Limit.ennL2_latticeBracket_rpow_neg` — the constant `S_q` of `eq:P08-q`, read as an `ℓ²` norm in
  `[0,∞]`.
* `Limit.l1L2Norm_gevreyMul_le`, with its instances `Limit.l1L2Norm_gevreyMul_zero_le` and
  `Limit.l1L2Norm_gevreyMul_one_le` — **the `ℓ¹_k` embedding the Region-I piece runs on.** Its
  datum is `⟨·⟩^r e^{λ(t)⟨·⟩^s}ŵ`, which is the energy carrier `𝖡ŵ` divided by `⟨k,η⟩^{σ+1−r}`;
  spending `q = ⌊d/2⌋+1` of those unused powers against `⟨k⟩ ≤ ⟨k,η⟩` and Cauchy–Schwarz in `k`
  gives `‖⟨·⟩^r e^{λ⟨·⟩^s}ŵ‖_{ℓ¹_kL²_η} ≤ S_q·‖𝖡ŵ‖_{ℓ²_kL²_η}`. **This is what lets the Region-I
  lattice factor be measured in `ℓ²` rather than `ℓ¹`**, and hence what keeps `ass:P08-W`'s
  `γ_W ≥ 1` sufficient: the `ℓ¹` route would need `γ_W > 1 + d/2` and would exclude the Coulomb
  case. GATE P22-A moved Region I's datum from `r = 0` to `r = 1`, which is why the order is a
  parameter here; the side condition tightens from `q ≤ σ + 1` to `q ≤ σ` and is still the
  hierarchy's own (`Limit.qOrder_le_sigma`).

## Interval and regime

No `t`-sign condition, no parameter restriction beyond `q + r ≤ σ + 1` (which
`Limit.qOrder_le_sigma` derives from the hierarchy at the orders `r ∈ {0, 1}` used here), every
`d`, every coefficient field. Everything except `ofReal_abs_re_coeffPairing_le` is hypothesis-free
apart from measurability.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-q` (`S_q`), `eq:P08-T1` and
`eq:P08-T2` (the trilinear cores, whose two weight placements are the two routes this module
supports).
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Cauchy–Schwarz in `[0,∞]` -/

/-- **Cauchy–Schwarz for the absolute pairing, in `[0,∞]`.**

    ∑'_k ∫⁻_η F(k,η)·G(k,η) ≤ ‖F‖_{ℓ²_kL²_η}·‖G‖_{ℓ²_kL²_η} .

Hölder at `p = q = 2` on each velocity fibre (`ENNReal.lintegral_mul_le_Lp_mul_Lq`) followed by the
discrete Cauchy–Schwarz `CylinderFourier.ennL2_tsum_mul_le` in the mode index. Total: both sides may
be `⊤`, no summability and no integrability; the only hypotheses are the fibrewise measurability
Hölder needs.

Regime: every `d`, every pair of `[0,∞]`-valued coefficient families. Faithfulness: exact (helper;
no source label). -/
theorem tsum_lintegral_mul_le_ennMixedL2_mul
    (F G : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hF : ∀ k, AEMeasurable (F k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hG : ∀ k, AEMeasurable (G k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), F k η * G k η)
      ≤ ennMixedL2 F * ennMixedL2 G := by
  have hfib : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), F k η * G k η)
        ≤ ennFiberL2 F k * ennFiberL2 G k := by
    intro k
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (f := F k) (g := G k) (hF k) (hG k)
    simp only [Pi.mul_apply] at h
    rw [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num] at h
    have e1 : ∀ K : EuclideanSpace ℝ (Fin d) → ℝ≥0∞,
        (∫⁻ η : EuclideanSpace ℝ (Fin d), K η ^ (2 : ℝ))
          = ∫⁻ η : EuclideanSpace ℝ (Fin d), K η ^ 2 :=
      fun K => lintegral_congr fun η => ENNReal.rpow_two _
    rw [e1 (F k), e1 (G k)] at h
    exact h
  calc (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), F k η * G k η)
      ≤ ∑' k : LatticeVec d, ennFiberL2 F k * ennFiberL2 G k := ENNReal.tsum_le_tsum hfib
    _ ≤ ennL2 (ennFiberL2 F) * ennL2 (ennFiberL2 G) := ennL2_tsum_mul_le _ _
    _ = ennMixedL2 F * ennMixedL2 G := rfl

/-! ## From the signed pairing to the absolute one -/

/-- **`|Re⟪a,b⟫|` is dominated by the absolute pairing in `[0,∞]`.**

    ofReal |Re ⟪a, b⟫| ≤ ∑'_k ∫⁻_η ‖â_k(η)‖·‖b̂_k(η)‖ .

Three unconditional steps — `|Re z| ≤ ‖z‖`, `‖∫ f‖ₑ ≤ ∫⁻‖f‖ₑ` and `‖conj(a)·b‖ₑ = ‖a‖ₑ‖b‖ₑ` — plus
one that is not: the mode series must converge absolutely, which is `habs`.

⚠ **`habs` is load-bearing, not bureaucratic.** `Limit.coeffPairing` is a `tsum` of Bochner
integrals; on a non-absolutely-convergent mode family it is Mathlib's junk value `0`, and the
inequality above would then be a *true but useless* `0 ≤ …`, while the version this file's consumers
need — with the pairing on the left of a chain that ends at a finite bound — would be false. The
landed `Limit.abs_re_coeffPairing_le` pays the same price in a different currency (two
`weightedCoeffSq ≠ ⊤` hypotheses).

Regime: every `d`, every pair of coefficient fields. Faithfulness: exact (helper; no source
label). -/
theorem ofReal_abs_re_coeffPairing_le (a b : MixedCoeffField d d)
    (habs : Summable fun k : LatticeVec d =>
      ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖) :
    ENNReal.ofReal |(coeffPairing a b).re|
      ≤ ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖a k η‖ₑ * ‖b k η‖ₑ := by
  classical
  have h1 : |(coeffPairing a b).re| ≤ ‖coeffPairing a b‖ := Complex.abs_re_le_norm _
  have h2 : ‖coeffPairing a b‖
      ≤ ∑' k : LatticeVec d,
          ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖ := by
    rw [coeffPairing]
    exact norm_tsum_le_tsum_norm habs
  have h3 : ENNReal.ofReal (∑' k : LatticeVec d,
        ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖)
      = ∑' k : LatticeVec d,
          ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖ :=
    ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) habs
  have h4 : ∀ k : LatticeVec d,
      ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖a k η‖ₑ * ‖b k η‖ₑ := by
    intro k
    rw [ofReal_norm_eq_enorm]
    refine le_trans (enorm_integral_le_lintegral_enorm _) (le_of_eq ?_)
    refine lintegral_congr fun η => ?_
    rw [enorm_mul, ← ofReal_norm_eq_enorm ((starRingEnd ℂ) (a k η)), RCLike.norm_conj,
      ofReal_norm_eq_enorm]
  calc ENNReal.ofReal |(coeffPairing a b).re|
      ≤ ENNReal.ofReal (∑' k : LatticeVec d,
          ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖) :=
        ENNReal.ofReal_le_ofReal (le_trans h1 h2)
    _ = ∑' k : LatticeVec d,
          ENNReal.ofReal ‖∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (a k η) * b k η‖ := h3
    _ ≤ _ := ENNReal.tsum_le_tsum h4

/-! ## The weighted datum in `[0,∞]` -/

/-- The `ℝ≥0∞`-norm of the weighted datum, with the weight pulled out. -/
theorem enorm_gevreyMul (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖gevreyMul P t r w k η‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s k η) * ‖w k η‖ₑ := by
  rw [← ofReal_norm_eq_enorm, norm_gevreyMul, ENNReal.ofReal_mul
    (sobolevGevreyWeight_nonneg _ _ _ _ _), ofReal_norm_eq_enorm]

/-- **The weighted `ℓ²_kL²_η` norm of the datum is `weightedCoeffSq^{1/2}`** — the carrier bridge
`Limit.ennMixedL2_weighted_sq`, read at `gevreyMul`. -/
theorem ennMixedL2_gevreyMul_sq (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d) :
    ennMixedL2 (fun k η => ‖gevreyMul P t r w k η‖ₑ) ^ 2
      = weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry w) := by
  have hcongr : (fun k η => ‖gevreyMul P t r w k η‖ₑ)
      = fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s k η) * ‖w k η‖ₑ := by
    funext k η
    exact enorm_gevreyMul P t r w k η
  rw [hcongr]
  exact ennMixedL2_weighted_sq _ w

/-- The weighted datum inherits fibrewise measurability from the datum: the weight is continuous
(`CylinderFourier.measurable_sobolevGevreyWeight`).

Relocated here from `Limit/Forcing/Assembly.lean` at the P22 Layer A landing (statement and name
unchanged): it is a fact about `gevreyMul`, not about `eq:P08-main`, and `Limit/Forcing/
MomentNorm.lean` needs it without needing the P21 assembly. -/
theorem aestronglyMeasurable_gevreyMul (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d)
    (k : LatticeVec d)
    (hw : AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (gevreyMul P t r w k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hW : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) =>
        ((sobolevGevreyWeight r (lam P t) P.s k η : ℝ) : ℂ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_sobolevGevreyWeight r (lam P t) P.s k)).aestronglyMeasurable
  exact hW.mul hw

/-- The `ℝ≥0∞`-norm fibre of the weighted datum is a.e.-measurable. Relocated here from
`Limit/Forcing/Assembly.lean` together with `aestronglyMeasurable_gevreyMul`. -/
theorem aemeasurable_enorm_gevreyMul (P : LDParameters d) (t r : ℝ) (w : MixedCoeffField d d)
    (k : LatticeVec d)
    (hw : AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ‖gevreyMul P t r w k η‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (aestronglyMeasurable_gevreyMul P t r w k hw).enorm

/-! ## `S_q` as an `ℓ²` norm in `[0,∞]` -/

/-- **`eq:P08-q`'s constant, in `[0,∞]`.** `‖⟨·⟩^{-q}‖_{ℓ²} = S_q` at `q = ⌊d/2⌋+1`. -/
theorem ennL2_latticeBracket_rpow_neg :
    ennL2 (fun m : LatticeVec d =>
        ENNReal.ofReal (latticeBracket m ^ (-((Nonlinear.qOrder d : ℕ) : ℝ))))
      = ENNReal.ofReal (Nonlinear.Sq d) := by
  classical
  set q : ℝ := ((Nonlinear.qOrder d : ℕ) : ℝ) with hqdef
  have hqcrit : (d : ℝ) / 2 < q := Nonlinear.qOrder_gt_half d
  have hsq : ∀ m : LatticeVec d,
      ENNReal.ofReal (latticeBracket m ^ (-q)) ^ 2
        = ENNReal.ofReal (latticeBracket m ^ (-(2 * q))) := by
    intro m
    have hb : (0 : ℝ) ≤ latticeBracket m := latticeBracket_nonneg m
    have hreal : (latticeBracket m ^ (-q)) ^ 2 = latticeBracket m ^ (-(2 * q)) := by
      rw [← Real.rpow_natCast (latticeBracket m ^ (-q)) 2, ← Real.rpow_mul hb]
      norm_num
      ring_nf
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hb _), hreal]
  have hsum : Summable fun m : LatticeVec d => latticeBracket m ^ (-(2 * q)) :=
    summable_latticeBracket_rpow_neg (d := d) hqcrit
  have htsum : (∑' m : LatticeVec d, ENNReal.ofReal (latticeBracket m ^ (-q)) ^ 2)
      = ENNReal.ofReal (∑' m : LatticeVec d, latticeBracket m ^ (-(2 * q))) := by
    rw [tsum_congr hsq]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun m => Real.rpow_nonneg (latticeBracket_nonneg m) _) hsum).symm
  have hS0 : (0 : ℝ) ≤ ∑' m : LatticeVec d, latticeBracket m ^ (-(2 * q)) :=
    tsum_nonneg fun m => Real.rpow_nonneg (latticeBracket_nonneg m) _
  have hSqdef : Nonlinear.Sq d
      = Real.sqrt (∑' m : LatticeVec d, latticeBracket m ^ (-(2 * q))) := by
    rw [Nonlinear.Sq, latticeBracketConst, hqdef]
  rw [ennL2, htsum, ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    hSqdef, Real.sqrt_eq_rpow]
  norm_num

/-! ## The `ℓ¹_k` embedding of the Region-I datum -/

/-- **`‖W_{r,λ(t),s}ŵ‖_{ℓ¹_kL²_η} ≤ S_q·‖𝖡ŵ‖_{ℓ²_kL²_η}` for every datum order `r` with
`q + r ≤ σ + 1`** — the `ℓ¹_k` embedding that pays for measuring Region I's lattice factor in `ℓ²`
instead of `ℓ¹`.

The datum of `lem:P08-T2`'s outer-multiplier piece is `G(Y) = ⟨Y⟩^r e^{λ(t)⟨Y⟩^s}|ŵ(Y)|`, which is
the energy carrier `𝖡ŵ` divided by `⟨Y⟩^{σ+1−r}`. Of those `σ + 1 − r` unused polynomial powers,
`q` are spent against `⟨k⟩ ≤ ⟨k,η⟩` to make the mode series `ℓ¹`, by Cauchy–Schwarz with the
constant `S_q = (∑_k⟨k⟩^{-2q})^{1/2}`; the rest are simply discarded (`⟨Y⟩ ≥ 1`). This is where
`q + r ≤ σ + 1` is used, and at the orders this packet needs (`r = 0` and `r = 1`) it is the
hierarchy's own `σ > b + d + 10`.

Everything is in `[0,∞]`: no summability, no `MemLp`, both sides may be `⊤`.

Regime: every real `t`, every `d`, every `P`, every datum order `r` with `q + r ≤ σ + 1`, every
coefficient field. Faithfulness: exact. -/
theorem l1L2Norm_gevreyMul_le (P : LDParameters d) (t : ℝ) {r : ℝ}
    (hr : ((Nonlinear.qOrder d : ℕ) : ℝ) + r ≤ P.sigma + 1) (w : MixedCoeffField d d)
    (hw : ∀ k, AEStronglyMeasurable (w k) volume) :
    l1L2Norm (gevreyMul P t r w)
      ≤ ENNReal.ofReal (Nonlinear.Sq d)
        * ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ) := by
  classical
  set q : ℝ := ((Nonlinear.qOrder d : ℕ) : ℝ) with hqdef
  have hq0 : (0 : ℝ) ≤ q := by positivity
  -- the pointwise comparison of the two data
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖gevreyMul P t r w k η‖ₑ
        ≤ ENNReal.ofReal (latticeBracket k ^ (-q))
          * ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ := by
    intro k η
    have hXpos : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
    have hX1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
    have hlb : latticeBracket k ≤ mixedBracket k η := latticeBracket_le_mixedBracket k η
    have hlbpos : (0 : ℝ) < latticeBracket k :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
    -- `W_r ≤ ⟨k⟩^{-q}·W_{σ+1}`
    have hweight : sobolevGevreyWeight r (lam P t) P.s k η
        ≤ latticeBracket k ^ (-q) * sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η := by
      rw [sobolevGevreyWeight_order_shift r (P.sigma + 1) (lam P t) P.s k η]
      refine mul_le_mul_of_nonneg_right ?_ (sobolevGevreyWeight_nonneg _ _ _ _ _)
      calc mixedBracket k η ^ (r - (P.sigma + 1)) ≤ mixedBracket k η ^ (-q) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ ≤ latticeBracket k ^ (-q) :=
            Real.rpow_le_rpow_of_nonpos hlbpos hlb (neg_nonpos.mpr hq0)
    rw [enorm_gevreyMul, enorm_gevreyMul, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (latticeBracket_nonneg k) _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hweight) le_rfl
  -- fibrewise, in `L²`
  have hfib : ∀ k : LatticeVec d,
      eLpNorm (gevreyMul P t r w k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ENNReal.ofReal (latticeBracket k ^ (-q))
          * ennFiberL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ) k := by
    intro k
    rw [← ennFiberL2_enorm_eq_eLpNorm (gevreyMul P t r w) k
      (aestronglyMeasurable_gevreyMul P t r w k (hw k)), ennFiberL2, ennFiberL2]
    have hmono : (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖gevreyMul P t r w k η‖ₑ ^ 2)
        ≤ ENNReal.ofReal (latticeBracket k ^ (-q)) ^ 2
          * ∫⁻ η : EuclideanSpace ℝ (Fin d),
              ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ ^ 2 := by
      rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun η => ?_
      rw [← mul_pow]
      exact pow_le_pow_left' (hpt k η) 2
    calc (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖gevreyMul P t r w k η‖ₑ ^ 2) ^ ((2 : ℝ)⁻¹)
        ≤ (ENNReal.ofReal (latticeBracket k ^ (-q)) ^ 2
            * ∫⁻ η : EuclideanSpace ℝ (Fin d),
                ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ ^ 2) ^ ((2 : ℝ)⁻¹) :=
          ENNReal.rpow_le_rpow hmono (by norm_num)
      _ = ENNReal.ofReal (latticeBracket k ^ (-q))
            * (∫⁻ η : EuclideanSpace ℝ (Fin d),
                ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ ^ 2) ^ ((2 : ℝ)⁻¹) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
            ← ENNReal.rpow_natCast (ENNReal.ofReal (latticeBracket k ^ (-q))) 2,
            ← ENNReal.rpow_mul]
          norm_num
  calc l1L2Norm (gevreyMul P t r w)
      = ∑' k : LatticeVec d,
          eLpNorm (gevreyMul P t r w k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := rfl
    _ ≤ ∑' k : LatticeVec d, ENNReal.ofReal (latticeBracket k ^ (-q))
          * ennFiberL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ) k :=
        ENNReal.tsum_le_tsum hfib
    _ ≤ ennL2 (fun m : LatticeVec d => ENNReal.ofReal (latticeBracket m ^ (-q)))
          * ennL2 (ennFiberL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ)) :=
        ennL2_tsum_mul_le _ _
    _ = ENNReal.ofReal (Nonlinear.Sq d)
          * ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ) := by
        rw [hqdef, ennL2_latticeBracket_rpow_neg]
        rfl

/-- `Limit.l1L2Norm_gevreyMul_le` at the bare Gevrey datum `r = 0`, which is the form P21's
Region-I piece consumed. -/
theorem l1L2Norm_gevreyMul_zero_le (P : LDParameters d) (t : ℝ) (w : MixedCoeffField d d)
    (hw : ∀ k, AEStronglyMeasurable (w k) volume) :
    l1L2Norm (gevreyMul P t 0 w)
      ≤ ENNReal.ofReal (Nonlinear.Sq d)
        * ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ) :=
  l1L2Norm_gevreyMul_le P t (by linarith [qOrder_le_sigma P]) w hw

/-- **`Limit.l1L2Norm_gevreyMul_le` at the order-`1` datum `⟨Y⟩e^{λ(t)⟨Y⟩^s}ŵ`** — the datum of
`lem:P08-T2` as the source itself places it, and the form Region I produces after GATE P22-A moved
the outer streaming symbol off the lattice side. The side condition is `q ≤ σ`, which is
`Limit.qOrder_le_sigma`. -/
theorem l1L2Norm_gevreyMul_one_le (P : LDParameters d) (t : ℝ) (w : MixedCoeffField d d)
    (hw : ∀ k, AEStronglyMeasurable (w k) volume) :
    l1L2Norm (gevreyMul P t 1 w)
      ≤ ENNReal.ofReal (Nonlinear.Sq d)
        * ennMixedL2 (fun k η => ‖gevreyMul P t (P.sigma + 1) w k η‖ₑ) :=
  l1L2Norm_gevreyMul_le P t (by linarith [qOrder_le_sigma P]) w hw

end

end Limit

end LandauDamping
