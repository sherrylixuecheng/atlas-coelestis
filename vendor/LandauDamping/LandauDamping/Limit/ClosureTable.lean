import LandauDamping.Limit.ClosureTable.FieldFactor

/-!
# P18 Layer D, part 2 — the closure table for `eq:reg-profile`

`run_acceleration.md` §1.1 is explicit: *"What class of data is closed under every operation the
packet applies? Write the closure table operation-by-operation **before** planning the estimates."*
P08 paid for skipping that 44 times over. This module is that table, written as Lean rather than as
prose, for the vector field of `eq:reg-profile` — so that P20's planning pass starts from a
machine-checked closure statement rather than from a guess.

Nothing here is a new estimate. Every factor is landed; the content is the composition, the
constants (`Limit/ClosureTable/FieldFactor.lean`), and **which order each factor consumes**.

## The two facts that decide P20's design

`xlowNorm_regProfileRhs_le` exhibits them:

1. **The field is quadratic in `‖b‖_{X_low(q)}`** — the shear's field factor and its datum factor
   are both `b`. So a contraction argument needs a ball, not a global Lipschitz bound.
2. **The order-pair coupling `q+1 → q` touches only `f⁰`, which is fixed data.** The `b` side is
   measured at order `q` *everywhere* — in the field factor, in the quadratic term's datum, and in
   the streaming bracket — because `Limit.sobolevNormQ_sepsMoment_le_gain_one` buys back the order
   `Limit.sobolevNormQ_dtMoment_le` spends. The only `q+1` left is `xlowNorm P (q+1) f⁰`, which is
   the equilibrium and never iterates. **This is the favourable finding of risk P18-R2**, and it is
   what the `N = 1` Gaussian gain of Layer A purchased.

## ⚠ `ShearSummable` is an input, not a conclusion

`Limit.ShearSummable` is what makes `Limit.shearDot`'s `tsum` the intended object rather than
Mathlib's junk value `0`. It is carried here as an explicit hypothesis at every use, and the only
landed discharge anywhere is at the zero field (`CauchyRepair/UniqWitness.lean`). **P20 must
re-establish it at every Picard step**; it is registered as `MATH-P18-shearsummable-reg` in
`_formalization/deferrals.yaml` so that it cannot quietly be absorbed into "class hypotheses".

## ⚠ The hypothesis bundles are long, and deliberately unbundled

The blueprint elides them as "… the class hypotheses …". They are written out rather than packaged
into a new `structure`, so that P20 can see exactly which facts about `b`, `f⁰` and `W` each factor
consumes before deciding what its iterate class should carry.

## Interval and regime

Every `d` with `d < 2⌊P.m⌋`, every `q` with `q0Admissible P q`, every `0 < ε ≤ 1`, every `0 ≤ t`,
every `C_W > 0` and `γ_W ≥ 1`. The `t`-dependence is the single displayed power `(1+t)^{q}` or
`(1+t)^{q+1}`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:reg-profile` — as an assembled
closure statement. No item here carries a source label of its own; the labels belong to the landed
factors it composes.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 12 — the background term -/

/-- **The background term of `eq:reg-profile` is closed on `X_low(q) × X_low(q+1)`:**

    ‖𝓕_ε[b_0]·∇_v f⁰‖_{X_low(q)}
      ≤ C_bg·(1+t)^{q}·‖b‖_{X_low(q)}·‖f⁰‖_{X_low(q+1)} .

**Assembled, not proved.** `Limit.sobolevNormQ_shearDot_vector_le_of_field_bounds` (the product
estimate with the field factors already discharged) at the two bounds of `regField_modeSums_le`,
then `Limit.sum_sobolevNormQ_gradVCoeff_le` for the data factor. The constant is `ε`-free.

**The `q+1` sits on `f⁰` alone.** `b` enters only through the field, at order `q`; the equilibrium
enters at `q+1` because `Limit.gradVCoeff` is a velocity gradient. That asymmetry is fact (2) of the
module docstring and is what makes P20's iteration close.

Regime: every `d < 2⌊P.m⌋`, every `q` with `q0Admissible P q`, every `0 < ε ≤ 1`, every `0 ≤ t`.

Faithfulness: exact (the composition; every factor is landed and cited). -/
theorem xlowNorm_regBg_le (P : LDParameters d) (hqm : d < 2 * Nat.floor P.m) {q : ℝ}
    (hq : q0Admissible P q) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (b α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hbfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hJvel : IsVelocityMomentFamily (fun α => Jeps ε (b α)))
    (hJreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * Jeps ε (b 0) k (xToEuclidean ζ)))
    (hJL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q 0 0 k ξ * ‖Jeps ε (b α) k ξ‖) ^ 2))
    (hJfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Jeps ε (b α))) ≠ ⊤)
    (hf0meas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure d d))
    (hf0fib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (f0 α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf0fin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hshear : ∀ α : Fin d → ℕ,
      ShearSummable t (fieldCoeff ε W (b 0) t) (gradVCoeff f0 α)) :
    xlowNorm P q (fun α => mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α)))
      ≤ bgConst d P q C_W gamma * (1 + t) ^ q
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
          * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α)) := by
  classical
  have hq0 : (0 : ℝ) ≤ q := hq.pos.le
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdhalf : (d : ℝ) / 2 < q := by
    have h := hq.lt_of_dim
    linarith
  have hside : (d : ℝ) / 2 < q + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    linarith
  have hXb0 : (0 : ℝ) ≤ xlowNorm P q (fun α => mixedCoeffUncurry (b α)) :=
    xlowNorm_nonneg P q _
  have hMf0 : (0 : ℝ) ≤ xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α)) :=
    xlowNorm_nonneg P _ _
  have hFS0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma :=
    fieldSumConst_nonneg hqm hCW hside
  have hFL0 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q C_W gamma :=
    fieldL2Const_nonneg d (Nat.floor P.m) hqm hCW
  have hCJ0 : (0 : ℝ) ≤ CJlow d q := CJlow_nonneg d hq0
  have hS0 : (0 : ℝ) ≤ latticeBracketConst d q := (latticeBracketConst_pos hdhalf).le
  have hZ0 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ q :=
    Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) q
  have hT1 : (1 : ℝ) ≤ (1 + t) ^ q := one_le_one_add_rpow ht hq0
  have hA0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
      * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by positivity
  have hB0 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
      * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by positivity
  have hmode := fun j : Fin d => regField_modeSums_le P hqm hq hCW hgam W hW hε hε1 b
    hbfib hbfin hJvel hJreg hJL2 hJfin t j
  -- the field factor, recombined
  have hFle : fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
        + (Real.sqrt 2 * jbr t) ^ q
          * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
              * xlowNorm P q (fun α => mixedCoeffUncurry (b α)))
          * latticeBracketConst d q
      ≤ (1 + t) ^ q * uniqFieldConst d P q C_W gamma * CJlow d q
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
    rw [uniqFieldConst]
    exact field_factor_le hFS0 hFL0 hCJ0 hS0 hXb0 hT1
      (sqrt_two_jbr_rpow_le ht hq0 le_rfl)
  -- the data factor
  have hgradfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (gradVCoeff f0 α j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_gradVCoeff_fibre f0 α j k (hf0fib α k) (hf0fib _ k)
  have hgradfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (gradVCoeff f0 α j)) ≠ ⊤ := by
    intro α hα j
    exact (sobolevNormQ_gradVCoeff_le q f0 α j (hf0meas α) (hf0meas _) (hf0fin1 α hα)
      (weightedCoeffSq_ne_top_of_exponent_le (by linarith : q ≤ q + 1) _
        (hf0fin1 _ (mem_multiIndexLeDeg_sub_single hα j)))).1
  have hgrad := sum_sobolevNormQ_gradVCoeff_le P f0 hf0meas hf0fin1 le_rfl hMf0
  -- the per-index product estimate
  have hper : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α)))
        ≤ peetreConst q * (fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
              * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))
            + (Real.sqrt 2 * jbr t) ^ q
              * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
                  * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')))
              * latticeBracketConst d q)
            * ∑ j : Fin d, sobolevNormQ q (mixedCoeffUncurry (gradVCoeff f0 α j)) := by
    intro α hα
    exact sobolevNormQ_shearDot_vector_le_of_field_bounds P hq ht
      (fieldCoeff ε W (b 0) t) (gradVCoeff f0 α)
      (fun j => (hmode j).1) (fun j => (hmode j).2.2.1) (hgradfib α) (hgradfin α hα)
      (hshear α) hB0 (fun j => (hmode j).2.1) (fun j => (hmode j).2.2.2)
  have hF0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
        * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))
      + (Real.sqrt 2 * jbr t) ^ q
        * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')))
        * latticeBracketConst d q := by
    have h := mul_nonneg (mul_nonneg hZ0 hB0) hS0
    linarith
  have hKF0 : (0 : ℝ) ≤ peetreConst q * (fieldSumConst d (Nat.floor P.m) 0 q C_W gamma
        * CJlow d q * xlowNorm P q (fun α' => mixedCoeffUncurry (b α'))
      + (Real.sqrt 2 * jbr t) ^ q
        * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
            * xlowNorm P q (fun α' => mixedCoeffUncurry (b α')))
        * latticeBracketConst d q) :=
    mul_nonneg (peetreConst_nonneg q) hF0
  rw [xlowNorm_def]
  have hsum1 := Finset.sum_le_sum hper
  rw [← Finset.mul_sum] at hsum1
  refine le_trans hsum1 ?_
  refine le_trans (mul_le_mul_of_nonneg_left hgrad hKF0) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hFle (peetreConst_nonneg q))
    (mul_nonneg (uniqMomentCount_nonneg d P) hMf0)) (le_of_eq ?_)
  rw [bgConst]
  ring

/-! ## Item 13 — the quadratic term -/

/-- **The quadratic term of `eq:reg-profile` is closed on `X_low(q)`, quadratically:**

    ‖S_ε(𝓕_ε[b_0]·𝒟ₜ S_ε b)‖_{X_low(q)}
      ≤ C_quad(ε)·(1+t)^{q+1}·‖b‖_{X_low(q)}² .

Read `Limit.regQuadMoment` outside in — `sepsMoment ε (fun β => shearDot t 𝓕_ε[b_0]
(dtMoment t (sepsMoment ε b) β)) α` — and apply, in that order:
`Limit.xlowNorm_sepsMoment_le` (outer `S_ε`, `ε`-free),
`Limit.sobolevNormQ_shearDot_vector_le_of_field_bounds` at `regField_modeSums_le`'s two bounds
(the shear), and `Limit.xlowNorm_dtMoment_sepsMoment_le` (inner `𝒟ₜ S_ε`, the `O(1/ε)` factor).

**The quadratic shape comes from the field factor and the datum factor both being `‖b‖_{X_low(q)}`,
and both are at order `q`.** The inner `𝒟ₜ S_ε` would consume `q+1`; the `N = 1` Gaussian gain of
Layer A is what returns it. That is fact (2) of the module docstring, on the `b` side.

⚠ `hshear` is `Limit.ShearSummable` and is an **input**; see the module docstring.

Regime: every `d < 2⌊P.m⌋`, every `q` with `q0Admissible P q`, every `0 < ε ≤ 1`, every `0 ≤ t`.

Faithfulness: exact (the composition), with the cardinality factors of
`Limit.xlowNorm_sepsMoment_le` and `Limit.xlowNorm_dtMoment_sepsMoment_le` inherited into
`quadConst`. -/
theorem xlowNorm_regQuadMoment_le (P : LDParameters d) (hqm : d < 2 * Nat.floor P.m) {q : ℝ}
    (hq : q0Admissible P q) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (b α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hbfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hJvel : IsVelocityMomentFamily (fun α => Jeps ε (b α)))
    (hJreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * Jeps ε (b 0) k (xToEuclidean ζ)))
    (hJL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q 0 0 k ξ * ‖Jeps ε (b α) k ξ‖) ^ 2))
    (hJfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Jeps ε (b α))) ≠ ⊤)
    (hshear : ∀ β : Fin d → ℕ, ShearSummable t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β)) :
    xlowNorm P q (fun α => mixedCoeffUncurry (regQuadMoment ε W t b α))
      ≤ quadConst d P q ε C_W gamma * (1 + t) ^ (q + 1)
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) ^ 2 := by
  classical
  have hq0 : (0 : ℝ) ≤ q := hq.pos.le
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdhalf : (d : ℝ) / 2 < q := by
    have h := hq.lt_of_dim
    linarith
  have hside : (d : ℝ) / 2 < q + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    linarith
  have hXb0 : (0 : ℝ) ≤ xlowNorm P q (fun α => mixedCoeffUncurry (b α)) :=
    xlowNorm_nonneg P q _
  have hFS0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma :=
    fieldSumConst_nonneg hqm hCW hside
  have hFL0 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q C_W gamma :=
    fieldL2Const_nonneg d (Nat.floor P.m) hqm hCW
  have hCJ0 : (0 : ℝ) ≤ CJlow d q := CJlow_nonneg d hq0
  have hS0 : (0 : ℝ) ≤ latticeBracketConst d q := (latticeBracketConst_pos hdhalf).le
  have hZ0 : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t) ^ q :=
    Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) q
  have hT1 : (1 : ℝ) ≤ (1 + t) ^ q := one_le_one_add_rpow ht hq0
  have hB0 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
      * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by positivity
  have hmode := fun j : Fin d => regField_modeSums_le P hqm hq hCW hgam W hW hε hε1 b
    hbfib hbfin hJvel hJreg hJL2 hJfin t j
  have hFle : fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
        + (Real.sqrt 2 * jbr t) ^ q
          * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
              * xlowNorm P q (fun α => mixedCoeffUncurry (b α)))
          * latticeBracketConst d q
      ≤ (1 + t) ^ q * uniqFieldConst d P q C_W gamma * CJlow d q
          * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
    rw [uniqFieldConst]
    exact field_factor_le hFS0 hFL0 hCJ0 hS0 hXb0 hT1
      (sqrt_two_jbr_rpow_le ht hq0 le_rfl)
  have hF0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
      + (Real.sqrt 2 * jbr t) ^ q
        * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
            * xlowNorm P q (fun α => mixedCoeffUncurry (b α)))
        * latticeBracketConst d q := by
    have h := mul_nonneg (mul_nonneg hZ0 hB0) hS0
    have h2 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by positivity
    linarith
  -- the inner streaming data: fibres, finiteness, and the shear's two facts
  have hufib : ∀ (β : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (dtMoment t (sepsMoment ε b) β j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun β j k => aestronglyMeasurable_dtMoment_fibre t (sepsMoment ε b) β j k
      (aestronglyMeasurable_sepsMoment_fibre ε b β k (fun α' => hbfib α' k))
      (aestronglyMeasurable_sepsMoment_fibre ε b _ k (fun α' => hbfib α' k))
  have hufin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) β j)) ≠ ⊤ :=
    fun β hβ j => (sobolevNormQ_dtMoment_sepsMoment_le P hε q t b
      (mem_multiIndexLeDeg.mp hβ) j hbmeas hbfin).1
  have hgmeas : ∀ β : Fin d → ℕ, AEStronglyMeasurable (mixedCoeffUncurry
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)))
      (coeffMeasure d d) :=
    fun β => aestronglyMeasurable_shearDot_coeffMeasure t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β) (hufib β) (hshear β)
  have hgfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β))) ≠ ⊤ :=
    fun β hβ => weightedCoeffSq_shearDot_vector_ne_top P hq ht (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β) (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
      (hufib β) (hufin β hβ) (hshear β)
  -- outer `S_ε`
  have h8 := xlowNorm_sepsMoment_le P hε q
    (fun β => shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β))
    hgmeas hgfin
  -- the shear, per moment index
  have hper : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry
          (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)))
        ≤ peetreConst q * (fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
              * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
            + (Real.sqrt 2 * jbr t) ^ q
              * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
                  * xlowNorm P q (fun α => mixedCoeffUncurry (b α)))
              * latticeBracketConst d q)
            * ∑ j : Fin d, sobolevNormQ q
                (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) β j)) := by
    intro β hβ
    exact sobolevNormQ_shearDot_vector_le_of_field_bounds P hq ht
      (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)
      (fun j => (hmode j).1) (fun j => (hmode j).2.2.1) (hufib β) (hufin β hβ)
      (hshear β) hB0 (fun j => (hmode j).2.1) (fun j => (hmode j).2.2.2)
  -- inner `𝒟ₜ S_ε`
  have h10 := xlowNorm_dtMoment_sepsMoment_le P hε q t b hbmeas hbfin
  have habs : |t| = t := abs_of_nonneg ht
  rw [habs] at h10
  have hKF0 : (0 : ℝ) ≤ peetreConst q * (fieldSumConst d (Nat.floor P.m) 0 q C_W gamma
        * CJlow d q * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
      + (Real.sqrt 2 * jbr t) ^ q
        * (fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
            * xlowNorm P q (fun α => mixedCoeffUncurry (b α)))
        * latticeBracketConst d q) :=
    mul_nonneg (peetreConst_nonneg q) hF0
  -- `xlowNorm` of the sheared family, bounded through items 10 and the field factor
  have hg : xlowNorm P q (fun β => mixedCoeffUncurry
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)))
      ≤ peetreConst q * ((1 + t) ^ q * uniqFieldConst d P q C_W gamma * CJlow d q
            * xlowNorm P q (fun α => mixedCoeffUncurry (b α)))
          * ((1 + t) * ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
              * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m))
              * xlowNorm P q (fun α => mixedCoeffUncurry (b α))) := by
    rw [xlowNorm_def]
    have hsum1 := Finset.sum_le_sum hper
    rw [← Finset.mul_sum] at hsum1
    refine le_trans hsum1 ?_
    refine le_trans (mul_le_mul_of_nonneg_left h10 hKF0) ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFle (peetreConst_nonneg q)) ?_
    have h1 : (0 : ℝ) ≤ 1 + t := by linarith
    have h2 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
    have h4 : (0 : ℝ) ≤ sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m) := by
      have hg1 := sepsGainConst_nonneg 1 ε
      have hG1 := (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
      linarith
    positivity
  -- assemble, and merge the two `t`-powers
  have hNmG0 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
      * Nonlinear.GammaConst d (Nat.floor P.m) :=
    mul_nonneg (Nat.cast_nonneg _) (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have hpow : (1 + t) ^ q * (1 + t) = (1 + t) ^ (q + 1) := by
    have hpos : (0 : ℝ) < 1 + t := by linarith
    have hsp := Real.rpow_add hpos q 1
    rw [Real.rpow_one] at hsp
    rw [hsp]
  have hdef : (fun α : Fin d → ℕ => mixedCoeffUncurry (regQuadMoment ε W t b α))
      = fun α : Fin d → ℕ => mixedCoeffUncurry (sepsMoment ε
          (fun β => shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)) α) :=
    rfl
  rw [hdef]
  refine le_trans h8 (le_trans (mul_le_mul_of_nonneg_left hg hNmG0) (le_of_eq ?_))
  rw [quadConst, ← hpow]
  ring

/-! ## Item 14 — the closure statement P20 needs -/

/-- **The whole right-hand side of `RegProfileSolution.heqn` is closed:**

    ‖−𝓕_ε[b_0]·∇_v f⁰ − S_ε(𝓕_ε[b_0]·𝒟ₜ S_ε b)‖_{X_low(q)}
      ≤ C_rhs(ε)·(1+t)^{q+1}·( ‖b‖_{X_low(q)}·‖f⁰‖_{X_low(q+1)} + ‖b‖_{X_low(q)}² ) .

**This is the closure statement P20 needs**, and it exhibits the two facts of the module docstring:
the vector field is **quadratic** in `‖b‖_{X_low(q)}` (so a contraction argument needs a ball), and
it consumes `q+1` of the **equilibrium** while producing `q`, so the pair-of-orders coupling of
§4.4(iv) is confined to `f⁰`, which is *fixed data*. That is the favourable resolution of risk
**P18-R2**, and it holds because the `N = 1` Gaussian gain collapses `q+1 → q` on the `b` side
(`Limit.sobolevNormQ_sepsMoment_le_gain_one`).

Route: `Limit.sobolevNormQ_sub_le` and `Limit.sobolevNormQ_neg` per moment index, then items 12 and
13, with `(1+t)^{q} ≤ (1+t)^{q+1}` to put both terms under one power.

Regime and hypotheses: the union of items 12 and 13's.

Faithfulness: exact (the composition). -/
theorem xlowNorm_regProfileRhs_le (P : LDParameters d) (hqm : d < 2 * Nat.floor P.m) {q : ℝ}
    (hq : q0Admissible P q) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ} (ht : 0 ≤ t)
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbfib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (b α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hbfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b α)) ≠ ⊤)
    (hJvel : IsVelocityMomentFamily (fun α => Jeps ε (b α)))
    (hJreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * Jeps ε (b 0) k (xToEuclidean ζ)))
    (hJL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q 0 0 k ξ * ‖Jeps ε (b α) k ξ‖) ^ 2))
    (hJfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (Jeps ε (b α))) ≠ ⊤)
    (hf0meas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (f0 α)) (coeffMeasure d d))
    (hf0fib : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (f0 α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hf0fin1 : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q + 1)) (mixedCoeffUncurry (f0 α)) ≠ ⊤)
    (hshearG : ∀ α : Fin d → ℕ,
      ShearSummable t (fieldCoeff ε W (b 0) t) (gradVCoeff f0 α))
    (hshearD : ∀ β : Fin d → ℕ, ShearSummable t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β)) :
    xlowNorm P q (fun α => mixedCoeffUncurry
        (-(regBg ε W t (b 0) (gradVCoeff f0 α)) - regQuadMoment ε W t b α))
      ≤ rhsConst d P q ε C_W gamma * (1 + t) ^ (q + 1)
          * (xlowNorm P q (fun α => mixedCoeffUncurry (b α))
              * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α))
            + xlowNorm P q (fun α => mixedCoeffUncurry (b α)) ^ 2) := by
  classical
  have hq0 : (0 : ℝ) ≤ q := hq.pos.le
  have hXb0 : (0 : ℝ) ≤ xlowNorm P q (fun α => mixedCoeffUncurry (b α)) :=
    xlowNorm_nonneg P q _
  have hMf0 : (0 : ℝ) ≤ xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α)) :=
    xlowNorm_nonneg P _ _
  have hbg0 : (0 : ℝ) ≤ bgConst d P q C_W gamma := bgConst_nonneg d P hqm hq hCW hgam
  have hqu0 : (0 : ℝ) ≤ quadConst d P q ε C_W gamma :=
    quadConst_nonneg d P hqm hq ε hCW hgam
  have hpowle : (1 + t) ^ q ≤ (1 + t) ^ (q + 1) := one_add_rpow_le_rpow ht (by linarith)
  have hpow0 : (0 : ℝ) ≤ (1 + t) ^ (q + 1) :=
    Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) _
  -- measurability and finiteness of both terms, on the multi-indices the sum ranges over
  have hgradfib : ∀ (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (gradVCoeff f0 α j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun α j k => aestronglyMeasurable_gradVCoeff_fibre f0 α j k (hf0fib α k) (hf0fib _ k)
  have hgradfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (gradVCoeff f0 α j)) ≠ ⊤ := by
    intro α hα j
    exact (sobolevNormQ_gradVCoeff_le q f0 α j (hf0meas α) (hf0meas _) (hf0fin1 α hα)
      (weightedCoeffSq_ne_top_of_exponent_le (by linarith : q ≤ q + 1) _
        (hf0fin1 _ (mem_multiIndexLeDeg_sub_single hα j)))).1
  have hmode := fun j : Fin d => regField_modeSums_le P hqm hq hCW hgam W hW hε hε1 b
    hbfib hbfin hJvel hJreg hJL2 hJfin t j
  have hbgmeas : ∀ α : Fin d → ℕ, AEStronglyMeasurable
      (mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α))) (coeffMeasure d d) :=
    fun α => aestronglyMeasurable_shearDot_coeffMeasure t (fieldCoeff ε W (b 0) t)
      (gradVCoeff f0 α) (hgradfib α) (hshearG α)
  have hbgfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α))) ≠ ⊤ :=
    fun α hα => weightedCoeffSq_shearDot_vector_ne_top P hq ht (fieldCoeff ε W (b 0) t)
      (gradVCoeff f0 α) (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
      (hgradfib α) (hgradfin α hα) (hshearG α)
  have hufib : ∀ (β : Fin d → ℕ) (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (dtMoment t (sepsMoment ε b) β j k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun β j k => aestronglyMeasurable_dtMoment_fibre t (sepsMoment ε b) β j k
      (aestronglyMeasurable_sepsMoment_fibre ε b β k (fun α' => hbfib α' k))
      (aestronglyMeasurable_sepsMoment_fibre ε b _ k (fun α' => hbfib α' k))
  have hufin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (dtMoment t (sepsMoment ε b) β j)) ≠ ⊤ :=
    fun β hβ j => (sobolevNormQ_dtMoment_sepsMoment_le P hε q t b
      (mem_multiIndexLeDeg.mp hβ) j hbmeas hbfin).1
  have hgmeas : ∀ β : Fin d → ℕ, AEStronglyMeasurable (mixedCoeffUncurry
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)))
      (coeffMeasure d d) :=
    fun β => aestronglyMeasurable_shearDot_coeffMeasure t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β) (hufib β) (hshearD β)
  have hgfin : ∀ β ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
        (shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β))) ≠ ⊤ :=
    fun β hβ => weightedCoeffSq_shearDot_vector_ne_top P hq ht (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β) (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
      (hufib β) (hufin β hβ) (hshearD β)
  have hqmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (regQuadMoment ε W t b α)) (coeffMeasure d d) :=
    fun α => aestronglyMeasurable_sepsMoment ε
      (fun β => shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)) α hgmeas
  have hqfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q)
        (mixedCoeffUncurry (regQuadMoment ε W t b α)) ≠ ⊤ := by
    intro α hα
    exact (sobolevNormQ_sepsMoment_le hε q
      (fun β => shearDot t (fieldCoeff ε W (b 0) t) (dtMoment t (sepsMoment ε b) β)) α hgmeas
      (fun γ _ => hgfin _ (Nonlinear.mem_multiIndexLeDeg_sub γ hα))).1
  -- the triangle inequality, index by index
  have hsplit : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      sobolevNormQ q (mixedCoeffUncurry
          (-(regBg ε W t (b 0) (gradVCoeff f0 α)) - regQuadMoment ε W t b α))
        ≤ sobolevNormQ q (mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α)))
          + sobolevNormQ q (mixedCoeffUncurry (regQuadMoment ε W t b α)) := by
    intro α hα
    have hneg : mixedCoeffUncurry (-(regBg ε W t (b 0) (gradVCoeff f0 α)))
        = -mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α)) := by
      funext p; rfl
    have hsub : mixedCoeffUncurry
          (-(regBg ε W t (b 0) (gradVCoeff f0 α)) - regQuadMoment ε W t b α)
        = -mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α))
          - mixedCoeffUncurry (regQuadMoment ε W t b α) := by
      funext p; rfl
    rw [hsub]
    have h := sobolevNormQ_sub_le q (a := -mixedCoeffUncurry
        (regBg ε W t (b 0) (gradVCoeff f0 α)))
      (b := mixedCoeffUncurry (regQuadMoment ε W t b α))
      ((hbgmeas α).neg) (hqmeas α)
      (by rw [weightedCoeffSq_neg]; exact hbgfin α hα) (hqfin α hα)
    rwa [sobolevNormQ_neg] at h
  -- assemble
  have h12 := xlowNorm_regBg_le P hqm hq hCW hgam W hW hε hε1 ht b f0 hbfib hbfin hJvel hJreg
    hJL2 hJfin hf0meas hf0fib hf0fin1 hshearG
  have h13 := xlowNorm_regQuadMoment_le P hqm hq hCW hgam W hW hε hε1 ht b hbmeas hbfib hbfin
    hJvel hJreg hJL2 hJfin hshearD
  have hstep : xlowNorm P q (fun α => mixedCoeffUncurry
        (-(regBg ε W t (b 0) (gradVCoeff f0 α)) - regQuadMoment ε W t b α))
      ≤ xlowNorm P q (fun α => mixedCoeffUncurry (regBg ε W t (b 0) (gradVCoeff f0 α)))
        + xlowNorm P q (fun α => mixedCoeffUncurry (regQuadMoment ε W t b α)) := by
    rw [xlowNorm_def, xlowNorm_def, xlowNorm_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsplit
  refine le_trans hstep ?_
  have hbgpow : bgConst d P q C_W gamma * (1 + t) ^ q
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
        * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α))
      ≤ bgConst d P q C_W gamma * (1 + t) ^ (q + 1)
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
        * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α)) := by
    have h1 : bgConst d P q C_W gamma * (1 + t) ^ q
        ≤ bgConst d P q C_W gamma * (1 + t) ^ (q + 1) :=
      mul_le_mul_of_nonneg_left hpowle hbg0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hXb0) hMf0
  have hfinal : bgConst d P q C_W gamma * (1 + t) ^ (q + 1)
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
        * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α))
      + quadConst d P q ε C_W gamma * (1 + t) ^ (q + 1)
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) ^ 2
      ≤ rhsConst d P q ε C_W gamma * (1 + t) ^ (q + 1)
        * (xlowNorm P q (fun α => mixedCoeffUncurry (b α))
            * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α))
          + xlowNorm P q (fun α => mixedCoeffUncurry (b α)) ^ 2) := by
    rw [rhsConst]
    have hA : (0 : ℝ) ≤ (1 + t) ^ (q + 1)
        * (xlowNorm P q (fun α => mixedCoeffUncurry (b α))
            * xlowNorm P (q + 1) (fun α => mixedCoeffUncurry (f0 α))) :=
      mul_nonneg hpow0 (mul_nonneg hXb0 hMf0)
    have hB : (0 : ℝ) ≤ (1 + t) ^ (q + 1)
        * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) ^ 2 :=
      mul_nonneg hpow0 (sq_nonneg _)
    nlinarith [mul_nonneg hqu0 hA, mul_nonneg hbg0 hB]
  linarith [h12, h13, hbgpow, hfinal]

end

end Limit

end LandauDamping
