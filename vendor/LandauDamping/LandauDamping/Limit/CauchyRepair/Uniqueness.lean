import LandauDamping.Limit.CauchyRepair.LinPairing
import LandauDamping.Limit.CauchyRepair.Energy

/-!
# `thm:P15a-uniqueness`

The assembly. Blueprint items 43–46 of the re-planned Layer H, under `GATE-H3(A)` (the
unregularized half only) and `GATE-H4(β)` (the class carried as a structure).

## What is unconditional and what is not

**The equation is not a hypothesis anywhere below.** `U` and `U'` are `Limit.UnregProfileSolution`
terms, so `eq:unreg-profile` comes from their `heqn` field through
`Limit.unreg_diff_hasDerivAt`; that is what the superseded `CauchyDifferenceData` could not say.

What *is* carried, and disclosed on each statement:

* `Limit.UnregClass` — the source's class `𝒰`, as size, regularity and symmetry (no equation);
* `Limit.UnregDiffLicense` — the pair-level analytic licences (pointwise lattice summability and
  the eight slots of `eq:P15a-exact-cancel`), which cannot be fields of a single-solution class
  because each mixes one solution's field with the other's data;
* on items 44–46, the **energy input** of `GATE-H1`: the identification of `d/ds‖h_α(s)‖²` with
  twice the real pairing at each multi-index. `Limit.sq_sobolevNormQ_hasDerivAt` proves it under one
  integrable dominating function, and the blueprint's item 44 leaves that slot open by design; it is
  discharged at the stationary family in `unreg_uniqueness_nonvacuous`.

## The conclusion is a.e., and deliberately

`unreg_uniqueness` concludes `coeffMeasure d d`-a.e. equality of the coefficient fields, which is
what an `L²`-based norm can see; the source writes `f = g`. The same narrowing, for the same
reason, that `MATH-P10a-uniqueness-ae` records for `thm:P10a-uniqueness`. The repair available
there — add a continuity hypothesis — is **not** taken here: this repository has no continuity
witness for a coefficient family, so the strengthened statement would have no confirmed non-vacuous
instance (`MATH-P10a-uniqueness-continuity-witness`, the mistake this packet must not repeat).

## Interval and regime

The horizon is `Set.Icc 0 T`; `d ≥ 1`; `q_0` admissible; the applied commutator estimate's integer
restriction `(N : ℝ) = q_0 + 1` and side condition `d/2 < q_0 + γ_W − N` come from `UnregClass`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `thm:P15a-uniqueness` and, for item 43, the `Lin` bound
of `prop:P15a-cauchy-repaired` at the unregularized equation
(`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D items 43–46). Register entries
`MATH-P15a-uniqueness-assembly`, `MATH-P10a-uniqueness-ae`, `MATH-P08-Wreal`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Item 43 — the `Lin` bound at the unregularized equation -/

set_option maxHeartbeats 1000000 in
-- The widest signature in the packet: four shear terms, each with its own measurability,
-- finiteness and summability data, all elaborated in one `have` block; the default budget does
-- not cover the resulting elaboration. Nothing here is slow to *check* once elaborated.
/-- **Blueprint item 43 — `prop:P15a-cauchy-repaired`'s `Lin` bound, unregularized instance.**

    ∑_{|α| ≤ ⌊m⌋} 2 Re⟪⟨∇⟩^{q_0}h_α, ⟨∇⟩^{q_0}F_α⟫
      ≤ 2‖h‖_{X_low}·(C_uniq·(1+t)^{q_0+2}·‖h‖_{X_low}) ,

where `h = â − â'` and `F` is `Limit.unreg_diff_hasDerivAt`'s right-hand side
(`Limit.unregDiffRhs`). Quadratic in `‖h‖_{X_low}`, which is what the Grönwall consumes.

## The four groups

The pairing splits into four (`Limit.unregDiffRhs_eq_four`, i.e. blueprint item 42 applied once),
and each is closed by one of the two shapes of `CauchyRepair/LinPairing.lean`:

* **(i)** `Ê[h_0]·(∇_v f̂⁰)_α` — field factor `O(‖h‖_{X_low})` by items 20–21 at the *difference*
  family, data factor `O(M)` by `sobolevNormQ_gradVCoeff_le`;
* **(ii)** `Ê[h_0]·(𝒟ₜâ)_α` — same field factor, data factor `O((1+t)M)`, the extra `(1+t)` being
  the streaming symbol's (finding **M1**) and the reason the class carries one Sobolev order above
  `q_0`;
* **(iii)** `Ê[â'_0]·𝒟ₜh_α` — the top-order transport term, whose pairing `eq:P15a-exact-cancel`
  replaces **exactly** by the commutator pairing before any estimate is made; both factors are then
  `‖h_α‖_{H^{q_0}}` and the field factor is `O(M)`;
* **(iv)** `Ê[â'_0]·(α_j h_{α−e_j})_j` — the lower-moment remainder the moment split produces, with
  no derivative on the data: field factor `O(M)`, data factor `O(‖h‖_{X_low})`.

## Hypotheses, and what is *not* among them

`hf0 : U.f0 = U'.f0` of the blueprint's display is **not needed** and is not carried: this
statement's right-hand side names `U.f0` on both sides already, so no matching hypothesis is
required. (Item 44 does need it, to invoke `unreg_diff_hasDerivAt`.)

Faithfulness: exact for the unregularized equation — the source's `Lin` bound at every multi-index,
with `prop:P15a-cauchy-repaired`'s own allowance that the constant may depend on `T`, here through
the explicit `(1+t)^{q_0+2}` of finding M1. Every divergence is inherited and recorded on the
estimate that carries it (`MATH-P15a-aniso-Hq0`, `MATH-P15a-commutator-modesum`), plus the two
disclosures of `UnregClass` and `UnregDiffLicense`. -/
theorem unreg_lin_pairing_le (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (U U' : UnregProfileSolution P W)
    (CU : UnregClass P W q0 T M C_W gamma N U) (CU' : UnregClass P W q0 T M C_W gamma N U')
    (L : UnregDiffLicense P W q0 T U U') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 α))).re
      ≤ 2 * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α))
          * (uniqConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2)
              * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α))) := by
  classical
  obtain ⟨ht0, htT⟩ := ht
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have hT0 : (0 : ℝ) ≤ T := le_trans ht0 htT
  have hM0 : (0 : ℝ) ≤ M := CU.M_nonneg hT0
  have hq0 := CU.hq0
  have hq00 : (0 : ℝ) ≤ q0 := hq0.pos.le
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdq0 : (d : ℝ) < q0 := hq0.lt_of_dim
  -- the difference family's data
  have hdmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry ((U.a t - U'.a t) α)) (coeffMeasure d d) :=
    fun α => diff_meas t α U U'
  have hdfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable ((U.a t - U'.a t) α k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α k => diff_measFibre t α k U U'
  have hdfin0 := diff_fin0 CU CU' t
  have hdfin1 := diff_fin1 CU CU' t
  have hdvel := diff_isVelocityMomentFamilyOn CU CU' t
  have hdS3 := diff_S3RegX CU CU' t
  have hdL2 := diff_integrable CU CU' t
  have hX0 : (0 : ℝ) ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)) :=
    xlowNorm_nonneg P q0 _
  have huMC0 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  -- the two field mode-sum bundles
  have hmodeD := fun (j : Fin d) => bareField_modeSums P CU.hq hq0 CU.hCW CU.hgam W CU.hW
    (U.a t - U'.a t) hdvel hdS3 hdL2 hdfin0 t j
  have hmodeU' := fun (j : Fin d) => bareField_modeSums P CU'.hq hq0 CU'.hCW CU'.hgam W CU'.hW
    (U'.a t) (isVelocityMomentFamilyOn_of_full _ (U'.hvel t)) (CU'.hS3 t) (CU'.hL2low t)
    (CU'.hfin0 t) t j
  -- fibre measurability and finiteness of the four sheared data families
  have hgradfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (gradVCoeff U.f0 α j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_gradVCoeff_fibre U.f0 α j k
      (CU.hf0measFibre α k) (CU.hf0measFibre _ k)
  have hgradfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (gradVCoeff U.f0 α j)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_gradVCoeff_le q0 U.f0 α j (CU.hf0meas α) (CU.hf0meas _)
      (CU.hf0fin1 α hα) (CU.hf0fin0 _ (mem_multiIndexLeDeg_sub_single hα j))).1
  have hmomfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (dtMoment t (U.a t) α j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_dtMoment_fibre t (U.a t) α j k
      (U.measFibre t α k) (U.measFibre t _ k)
  have hmomfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMoment t (U.a t) α j)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_dtMoment_le q0 t (U.a t) α j (U.hmeas t α) (U.hmeas t _)
      (CU.hfin1 t α hα) (CU.hfin0 t _ (mem_multiIndexLeDeg_sub_single hα j))).1
  have htopfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (dtMul t ((U.a t - U'.a t) α) j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_dtMul_fibre t ((U.a t - U'.a t) α) j k (hdfib α k)
  have htopfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (dtMul t ((U.a t - U'.a t) α) j)) ≠ ⊤ :=
    fun α hα j => weightedCoeffSq_dtMul_ne_top q0 t ((U.a t - U'.a t) α) j (hdfin1 α hα)
  have hlowfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) =>
          ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_const.mul (hdfib (α - Pi.single j 1) k)
  have hlowfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)) ≠ ⊤ :=
    fun α hα j => (sobolevNormQ_natCast_mul_le q0 (α j)
      ((U.a t - U'.a t) (α - Pi.single j 1))
      (hdfin0 _ (mem_multiIndexLeDeg_sub_single hα j))).1
  -- the four shear terms: product-measure measurability and finiteness
  have hmA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α)))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (hgradfib α)
      (L.hgradDiff t htmem α hα)
  have hmB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α)))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (hmomfib α)
      (L.hmomDiff t htmem α hα)
  have hmC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMul t ((U.a t - U'.a t) α))))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (htopfib α)
      (L.hmomTop t htmem α hα)
  have hmC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
              ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)))
        (coeffMeasure d d) :=
    fun α hα => aestronglyMeasurable_shearDot_coeffMeasure t _ _ (hlowfib α)
      (L.hmomLow t htmem α hα)
  have hfA : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1) (hgradfib α) (hgradfin α hα)
      (L.hgradDiff t htmem α hα)
  have hfB : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
          (dtMoment t (U.a t) α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeD j).1) (fun j => (hmodeD j).2.2.1) (hmomfib α) (hmomfin α hα)
      (L.hmomDiff t htmem α hα)
  have hfC1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W (U'.a t 0) t)
          (dtMul t ((U.a t - U'.a t) α)))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeU' j).1) (fun j => (hmodeU' j).2.2.1) (htopfib α) (htopfin α hα)
      (L.hmomTop t htmem α hα)
  have hfC2 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
        (shearDot t (bareFieldCoeff W (U'.a t 0) t)
          (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
            ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq0 ht0 _ _
      (fun j => (hmodeU' j).1) (fun j => (hmodeU' j).2.2.1) (hlowfib α) (hlowfin α hα)
      (L.hmomLow t htmem α hα)
  -- the commutator term
  have hmcomm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
          (commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t) ((U.a t - U'.a t) α)))
        (coeffMeasure d d) :=
    fun α hα => (L.hcancel t htmem α hα).hcommmeas
  have hfcomm : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry
        (commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t) ((U.a t - U'.a t) α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_zero_commCoeff_at_background_ne_top P CU'.hq hq0 CU'.hN
      CU'.hCW CU'.hgam (pmidOf_nonneg hq00) (hside_pmidOf CU'.hN CU'.hgam) W CU'.hW
      (U'.a t) (U'.hvel t) (CU'.hS3mid t) (CU'.hL2mid t)
      (CU'.hfinMid t) ((U.a t - U'.a t) α) (hdfib α) (hdfin0 α hα)
  -- `eq:P15a-exact-cancel` at the difference field and datum
  have hcancel : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
          (sobolevMulCoeff q0 (shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (dtMul t ((U.a t - U'.a t) α))))).re
        = (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
            (commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t)
              ((U.a t - U'.a t) α))).re :=
    fun α hα => re_coeffPairing_shearDot_dtMul_eq_comm q0 (bareFieldCoeff W (U'.a t 0) t)
      ((U.a t - U'.a t) α)
      (bareFieldCoeff_conj W (U'.a t 0) CU'.hWconj (CU'.hbconj t))
      (L.hcancel t htmem α hα)
  -- the four-term decomposition of the right-hand side
  have hF : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      unregDiffRhs W t (U.a t) (U'.a t) U.f0 α
        = -(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α))
          - shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α)
          - shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMul t ((U.a t - U'.a t) α))
          - shearDot t (bareFieldCoeff W (U'.a t 0) t)
              (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
                ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η) :=
    fun α hα => unregDiffRhs_eq_four W t (U.a t) (U'.a t) U.f0 α
      (L.hmomTop t htmem α hα) (L.hmomLow t htmem α hα)
  -- the split and the four Cauchy--Schwarz steps
  have hsplit := sum_two_re_pairing_le P (U.a t - U'.a t)
    (fun α => shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α))
    (fun α => shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α))
    (fun α => shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMul t ((U.a t - U'.a t) α)))
    (fun α => shearDot t (bareFieldCoeff W (U'.a t 0) t)
      (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η))
    (fun α => commCoeff q0 t (bareFieldCoeff W (U'.a t 0) t) ((U.a t - U'.a t) α))
    (fun α => unregDiffRhs W t (U.a t) (U'.a t) U.f0 α)
    hF (fun α _ => hdmeas α) hmA hmB hmC1 hmC2 hmcomm hdfin0 hfA hfB hfC1 hfC2 hfcomm hcancel
  -- the four group bounds
  have g1 := sum_shear_pairing_le P CU.hq hq0 CU.hCW CU.hgam W CU.hW ht0
    (U.a t - U'.a t) hdvel hdS3 hdL2 hdfin0 (U.a t - U'.a t)
    (fun α => gradVCoeff U.f0 α) hgradfib hgradfin
    (fun α hα => L.hgradDiff t htmem α hα)
    (Ma := xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)))
    (D := uniqMomentCount d P * M) hX0 le_rfl
    (sum_sobolevNormQ_gradVCoeff_le P U.f0 CU.hf0meas CU.hf0fin1 CU.hf0bound1 hM0)
  have g2 := sum_shear_pairing_le P CU.hq hq0 CU.hCW CU.hgam W CU.hW ht0
    (U.a t - U'.a t) hdvel hdS3 hdL2 hdfin0 (U.a t - U'.a t)
    (fun α => dtMoment t (U.a t) α) hmomfib hmomfin
    (fun α hα => L.hmomDiff t htmem α hα)
    (Ma := xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)))
    (D := (1 + t) * uniqMomentCount d P * M) hX0 le_rfl
    (sum_sobolevNormQ_dtMoment_le P ht0 (U.a t) (U.hmeas t) (CU.hfin1 t)
      (CU.hbound1 t htmem) hM0)
  have g3 := sum_comm_pairing_le P CU'.hq hq0 CU'.hN CU'.hCW CU'.hgam W CU'.hW ht0
    (U'.a t) (U'.hvel t) (CU'.hS3mid t) (CU'.hL2mid t) (CU'.hfinMid t) (U.a t - U'.a t)
    hdfib hdfin0 (Ma := M) hM0 (CU'.hboundMid t htmem)
  have g4 := sum_shear_pairing_le P CU'.hq hq0 CU'.hCW CU'.hgam W CU'.hW ht0
    (U'.a t) (isVelocityMomentFamilyOn_of_full _ (U'.hvel t)) (CU'.hS3 t) (CU'.hL2low t)
    (CU'.hfin0 t) (U.a t - U'.a t)
    (fun α => fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
      ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)
    hlowfib hlowfin (fun α hα => L.hmomLow t htmem α hα)
    (Ma := M)
    (D := uniqMomentCount d P
      * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)))
    hM0 (CU'.hbound0 t htmem)
    (sum_sobolevNormQ_lowerMoment_le P (U.a t - U'.a t) hdfin0 le_rfl hX0)
  -- assemble: dominate every `t`-power by `(1+t)^{q_0+2}`
  refine le_trans hsplit ?_
  obtain ⟨Xh, hXdef⟩ : ∃ x : ℝ,
      x = xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)) := ⟨_, rfl⟩
  rw [← hXdef] at g1 g2 g3 g4 hX0 ⊢
  have hPW : (1 + t) ^ (q0 + 1) ≤ (1 + t) ^ (q0 + 2) := one_add_rpow_le_rpow ht0 (by linarith)
  have hmulPW : (1 + t) ^ (q0 + 1) * (1 + t) = (1 + t) ^ (q0 + 2) := by
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hsp := Real.rpow_add hpos (q0 + 1) 1
    rw [Real.rpow_one] at hsp
    have hadd : q0 + 1 + (1 : ℝ) = q0 + 2 := by ring
    rw [hadd] at hsp
    rw [hsp]
  have hufc0 : (0 : ℝ) ≤ uniqFieldConst d P q0 C_W gamma :=
    uniqFieldConst_nonneg d P CU.hq hq0 CU.hCW CU.hgam
  have hK0 : (0 : ℝ) ≤ peetreConst q0 * uniqFieldConst d P q0 C_W gamma
      * uniqMomentCount d P * M := by
    have hpe : (0 : ℝ) ≤ peetreConst q0 := peetreConst_nonneg q0
    exact mul_nonneg (mul_nonneg (mul_nonneg hpe hufc0) huMC0) hM0
  have hXsq0 : (0 : ℝ) ≤ Xh ^ 2 := sq_nonneg _
  have hnormPW : (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 1) * Xh ^ 2
      ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPW hK0) hXsq0
  have e1 : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
        * Xh * (uniqMomentCount d P * M) * Xh
      ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 := by
    have hE : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
          * Xh * (uniqMomentCount d P * M) * Xh
        = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
          * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 1) * Xh ^ 2 := by
      ring
    rw [hE]
    exact hnormPW
  have e2 : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
        * Xh * ((1 + t) * uniqMomentCount d P * M) * Xh
      = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 := by
    rw [← hmulPW]
    ring
  have e4 : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
        * M * (uniqMomentCount d P * Xh) * Xh
      ≤ (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
        * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 2) * Xh ^ 2 := by
    have hE : peetreConst q0 * uniqFieldConst d P q0 C_W gamma * (1 + t) ^ (q0 + 1)
          * M * (uniqMomentCount d P * Xh) * Xh
        = (peetreConst q0 * uniqFieldConst d P q0 C_W gamma
          * uniqMomentCount d P * M) * (1 + t) ^ (q0 + 1) * Xh ^ 2 := by
      ring
    rw [hE]
    exact hnormPW
  rw [uniqConst]
  linarith [g1, g2, g3, g4, e1, e2, e4]

/-! ## Item 44 — the Grönwall closure -/

/-- **Blueprint item 44 — `prop:P15a-cauchy-repaired`/`eq:P15-cauchy-concl` at `ε = ε'`.**

    ‖â(t) − â'(t)‖_{X_low} ≤ √#{α}·√(gronwallBound (‖â(0)−â'(0)‖²_{sq}) (2#{α}C+1) 0 t)

on `[0, T]`, with `C = C_uniq·(1+T)^{q_0+2}`.

Route: item 43 discharges the Grönwall engine's `hbd` at `R = 0`, the energy input supplies its
`hderiv` through `Limit.sq_xlowNorm_hasDerivAt`, and `Limit.xlowNorm_le_card_mul_sqXlow` descends
from the squared class — the **one** place `Limit/Classes.lean`'s sum-of-norms convention is traded
against a root-sum-of-squares.

## The energy input

`henergy` is `GATE-H1`'s identification of `d/ds‖h_α(s)‖²_{H^{q_0}}` with twice the real pairing, at
each multi-index. `Limit.sq_sobolevNormQ_hasDerivAt` **proves** it, at the cost of one integrable
dominating function for the frequency-wise energy derivative; the blueprint's item 44 leaves the
slot open, and it is discharged at the stationary family in `unreg_uniqueness_nonvacuous`.

Faithfulness: weaker: the conclusion is `eq:P15-cauchy-concl` with `Rem ≡ 0`, and the constant
carries the two conversions the blueprint prices — item 38's `xlowNorm` sum-of-norms convention (the
factor `√#{α}`) and item 39's Grönwall on the square (the rate `2#{α}C+1`); the source's `C_T` is
not claimed. The energy identity is a hypothesis here rather than a theorem, for the reason
`MATH-P09-frozen`/`MATH-P15a-energy-fieldlevel` record. -/
theorem unreg_cauchy_stability (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (U U' : UnregProfileSolution P W)
    (CU : UnregClass P W q0 T M C_W gamma N U) (CU' : UnregClass P W q0 T M C_W gamma N U')
    (L : UnregDiffLicense P W q0 T U U') (hT0 : 0 ≤ T)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U'.a s) α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 α))).re) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α))
        ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
            * Real.sqrt (gronwallBound (sqXlow P q0 (U.a 0 - U'.a 0))
                (cauchyGronRate P (uniqConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))) 0 t) := by
  classical
  have hM0 : (0 : ℝ) ≤ M := CU.M_nonneg hT0
  have hC0 : (0 : ℝ) ≤ uniqConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2) :=
    mul_nonneg (uniqConst_nonneg d P CU.hq CU.hq0 CU.hN CU.hCW CU.hgam hM0)
      (Real.rpow_nonneg (by linarith) _)
  -- the derivative of the squared class, from the energy input
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun s => sqXlow P q0 (U.a s - U'.a s))
        ((fun τ : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 ((U.a τ - U'.a τ) α))
                (sobolevMulCoeff q0 (unregDiffRhs W τ (U.a τ) (U'.a τ) U.f0 α))).re) t) t := by
    intro t ht
    exact sq_xlowNorm_hasDerivAt P q0 (fun s => U.a s - U'.a s)
      (fun α => unregDiffRhs W t (U.a t) (U'.a t) U.f0 α) (henergy t ht)
  -- the differential inequality, at `R = 0`
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (fun τ : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 ((U.a τ - U'.a τ) α))
                (sobolevMulCoeff q0 (unregDiffRhs W τ (U.a τ) (U'.a τ) U.f0 α))).re) t
        ≤ 2 * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α))
            * ((uniqConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))
                * xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)) + 0) := by
    intro t ht
    obtain ⟨ht0, htT⟩ := ht
    have hX0 : (0 : ℝ) ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry ((U.a t - U'.a t) α)) :=
      xlowNorm_nonneg P q0 _
    have hPT : (1 + t) ^ (q0 + 2) ≤ (1 + T) ^ (q0 + 2) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith [CU.hq0.pos])
    have hUC0 : (0 : ℝ) ≤ uniqConst d P q0 M C_W gamma N :=
      uniqConst_nonneg d P CU.hq CU.hq0 CU.hN CU.hCW CU.hgam hM0
    refine le_trans (unreg_lin_pairing_le P U U' CU CU' L ⟨ht0, htT⟩) ?_
    have hstep : uniqConst d P q0 M C_W gamma N * (1 + t) ^ (q0 + 2)
        ≤ uniqConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2) :=
      mul_le_mul_of_nonneg_left hPT hUC0
    nlinarith [hstep, hX0, mul_nonneg hX0 hX0]
  -- the Grönwall engine
  have hgron := sqXlow_le_gronwallBound P hC0 (le_refl (0 : ℝ))
    (fun s => U.a s - U'.a s)
    (fun τ : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      2 * (coeffPairing (sobolevMulCoeff q0 ((U.a τ - U'.a τ) α))
            (sobolevMulCoeff q0 (unregDiffRhs W τ (U.a τ) (U'.a τ) U.f0 α))).re)
    hderiv hbd
  have hzero : ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
  rw [hzero] at hgron
  intro t ht
  refine le_trans (xlowNorm_le_card_mul_sqXlow P q0 (U.a t - U'.a t)) ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgron t ht)) (Real.sqrt_nonneg _)

/-! ## From a vanishing functional to a.e. vanishing -/

/-- **A coefficient field with vanishing weighted square is a.e. zero.** The Sobolev weight is
strictly positive at every frequency, so `∫⁻ (weight·‖a‖)² d(coeffMeasure) = 0` forces `a = 0`
`coeffMeasure`-a.e. — one application of `lintegral_eq_zero_iff'` on the *product* measure, which is
what `CylinderFourier.weightedCoeffSq_eq_lintegral` makes available.

This is the step that makes `thm:P15a-uniqueness`' conclusion a.e. rather than pointwise: an
`L²`-based norm sees nothing finer.

Faithfulness: exact (helper; no source label). -/
theorem ae_eq_zero_of_weightedCoeffSq_eq_zero (q : ℝ) {a : CoeffIndex d d → ℂ}
    (ha : AEStronglyMeasurable a (coeffMeasure d d))
    (h : weightedCoeffSq (sobolevWeight q) a = 0) :
    a =ᵐ[coeffMeasure d d] 0 := by
  classical
  have hwm : Measurable fun p : CoeffIndex d d => sobolevWeight q p.1 p.2 :=
    measurable_from_prod_countable_right fun k => measurable_sobolevWeight q k
  have hmeas : AEMeasurable
      (fun p : CoeffIndex d d => ENNReal.ofReal (sobolevWeight q p.1 p.2) ^ 2 * ‖a p‖ₑ ^ 2)
      (coeffMeasure d d) :=
    ((hwm.ennreal_ofReal.pow_const 2).aemeasurable).mul (ha.enorm.pow_const 2)
  rw [weightedCoeffSq_eq_lintegral (measurable_sobolevWeight q) ha] at h
  have hpt := (lintegral_eq_zero_iff' hmeas).mp h
  filter_upwards [hpt] with p hp
  have hwpos : ENNReal.ofReal (sobolevWeight q p.1 p.2) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact sobolevWeight_pos q p.1 p.2
  have hsq : ‖a p‖ₑ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hp with h1 | h2
    · exact absurd h1 hwpos
    · exact h2
  have hnorm : ‖a p‖ₑ = 0 := by
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  simpa using hnorm

/-! ## Item 45 — `thm:P15a-uniqueness` -/

/-- **Blueprint item 45 — `thm:P15a-uniqueness`.** Two solutions of `eq:unreg-profile` in the class
`𝒰` sharing the same equilibrium and the same datum at `t = 0` agree, `coeffMeasure d d`-a.e., at
every multi-index and every time of the horizon.

⚠ **The equation is not a hypothesis anywhere in this statement.** `U` and `U'` are
`Limit.UnregProfileSolution` terms; `eq:unreg-profile` is discharged by their `heqn` field through
`Limit.unreg_diff_hasDerivAt`. That is what the superseded item 32 could not say.

Route: `h0` makes the initial squared class vanish, `gronwallBound 0 K 0 t = 0`
(`gronwallBound_ε0_δ0`), so item 44 gives `‖h(t)‖_{X_low} = 0`; each summand of that sum of
nonnegatives vanishes, hence each `weightedCoeffSq` does, and
`ae_eq_zero_of_weightedCoeffSq_eq_zero` converts that into a.e. equality of the two fields.

**Faithfulness: weaker — a.e. rather than pointwise.** The conclusion is equality of coefficient
fields in the `coeffMeasure`-a.e. sense, which is what an `L²`-based norm can see; the source writes
`f = g`. This is the same narrowing, for the same reason, that `MATH-P10a-uniqueness-ae` records for
`thm:P10a-uniqueness`, and the same repair (adding a continuity hypothesis) is **not** taken here:
this repository has no continuity witness for a coefficient family, so the strengthened statement
would have no confirmed non-vacuous instance
(`MATH-P10a-uniqueness-continuity-witness`). The statement further carries the class `UnregClass`,
the pair-level licences `UnregDiffLicense` and the energy input `henergy`, each disclosed where it
is defined. -/
theorem unreg_uniqueness (P : LDParameters d) {q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ} (U U' : UnregProfileSolution P W)
    (CU : UnregClass P W q0 T M C_W gamma N U) (CU' : UnregClass P W q0 T M C_W gamma N U')
    (L : UnregDiffLicense P W q0 T U U') (hT0 : 0 ≤ T)
    (henergy : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      HasDerivAt (fun s => sobolevNormQ q0 (mixedCoeffUncurry ((U.a s - U'.a s) α)) ^ 2)
        (2 * (coeffPairing (sobolevMulCoeff q0 ((U.a t - U'.a t) α))
              (sobolevMulCoeff q0 (unregDiffRhs W t (U.a t) (U'.a t) U.f0 α))).re) t)
    (h0 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), U.a 0 α = U'.a 0 α) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      mixedCoeffUncurry (U.a t α) =ᵐ[coeffMeasure d d] mixedCoeffUncurry (U'.a t α) := by
  classical
  have hstab := unreg_cauchy_stability P U U' CU CU' L hT0 henergy
  -- the initial squared class vanishes
  have hs0 : sqXlow P q0 (U.a 0 - U'.a 0) = 0 := by
    rw [sqXlow_def]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hzero : (U.a 0 - U'.a 0) α = (0 : MixedCoeffField d d) := by
      funext k η
      have := h0 α hα
      simp only [Pi.sub_apply, this]
      simp
    have huncurry : mixedCoeffUncurry ((U.a 0 - U'.a 0) α) = (0 : CoeffIndex d d → ℂ) := by
      rw [hzero]
      funext p
      rfl
    rw [huncurry, sobolevNormQ_zero_field]
    ring
  intro t ht α hα
  -- the Grönwall bound collapses
  have hgb : gronwallBound (sqXlow P q0 (U.a 0 - U'.a 0))
      (cauchyGronRate P (uniqConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))) 0 t = 0 := by
    rw [hs0]
    exact gronwallBound_ε0_δ0 _ _
  have hxl : xlowNorm P q0 (fun β => mixedCoeffUncurry ((U.a t - U'.a t) β)) ≤ 0 := by
    have hb := hstab t ht
    rw [hgb] at hb
    simpa using hb
  -- each summand of the `X_low` sum vanishes
  have hnn : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      (0 : ℝ) ≤ sobolevNormQ q0 (mixedCoeffUncurry ((U.a t - U'.a t) β)) :=
    fun β _ => sobolevNormQ_nonneg _ _
  have hsum0 : ∑ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q0 (mixedCoeffUncurry ((U.a t - U'.a t) β)) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg hnn)
    rw [← xlowNorm_def]
    exact hxl
  have hnorm0 : sobolevNormQ q0 (mixedCoeffUncurry ((U.a t - U'.a t) α)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 α hα
  -- hence the functional vanishes
  have hfin := diff_fin0 CU CU' t α hα
  have hfun0 : weightedCoeffSq (sobolevWeight q0)
      (mixedCoeffUncurry ((U.a t - U'.a t) α)) = 0 := by
    have htoReal : (weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry ((U.a t - U'.a t) α))).toReal = 0 := by
      have := hnorm0
      rw [sobolevNormQ] at this
      exact (Real.sqrt_eq_zero ENNReal.toReal_nonneg).mp this
    rcases (ENNReal.toReal_eq_zero_iff _).mp htoReal with h | h
    · exact h
    · exact absurd h hfin
  -- and the field is a.e. zero
  have hae := ae_eq_zero_of_weightedCoeffSq_eq_zero q0 (diff_meas t α U U') hfun0
  have hsub : mixedCoeffUncurry ((U.a t - U'.a t) α)
      = mixedCoeffUncurry (U.a t α) - mixedCoeffUncurry (U'.a t α) := by
    funext p
    rfl
  rw [hsub] at hae
  filter_upwards [hae] with p hp
  have hz : mixedCoeffUncurry (U.a t α) p - mixedCoeffUncurry (U'.a t α) p = 0 := hp
  exact sub_eq_zero.mp hz

end

end Limit

end LandauDamping
