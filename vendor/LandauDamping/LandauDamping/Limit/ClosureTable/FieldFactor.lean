import LandauDamping.Limit.Smoothing
import LandauDamping.Limit.CauchyRepair.LinPairing
import LandauDamping.Limit.Profile.QuadMoment

/-!
# P18 Layer D, part 1 — the constants of the closure table, and the field factor

The three constants of `Limit/ClosureTable.lean`'s closure statements, and the one estimate all
three share: the regularized field's two mode sums, expressed in `‖b‖_{X_low(q)}`.

## Why the field factor is landed here and not inlined

`Limit.bareField_modeSums` bounds the mode sums of the **bare** field of a family. The field of
`eq:reg-profile` is the **regularized** one — and `Limit.fieldCoeff_eq_bareFieldCoeff` is `rfl`, so
the regularized field *is* the bare field of the regularized family `α ↦ J_ε b_α`. That `rfl` is
the single most useful fact in this layer: it means every bare-field estimate applies verbatim, at
the cost of one factor `C_Jlow d q` from `Limit.xlowNorm_Jeps_le` to get back to `b` itself. Both
closure items call `regField_modeSums_le`, so it is proved once.

`field_factor_le` is the arithmetic that recombines the two mode-sum bounds into
`(1+t)^{q}·C_field·C_Jlow·‖b‖`, using `Limit.sqrt_two_jbr_rpow_le` and `(1+t)^{q} ≥ 1`. It is
stated over plain reals so that the inequality is visible rather than buried in a five-factor
`nlinarith`.

## Interval and regime

Every `d` with `d < 2⌊P.m⌋`, every `q` with `q0Admissible P q`, every `0 < ε ≤ 1`, every real `t`,
every `C_W > 0` and `γ_W ≥ 1`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:reg-profile` — assembly only. No
declaration here carries a source label of its own; the labels belong to the landed factors it
composes.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The constants -/

/-- **The background term's constant**, `C_bg = 2^{q}·C_field·C_Jlow·#α·d·(1+⌊m⌋)`.

`peetreConst` from the product estimate, `uniqFieldConst` from the field mode sums, `CJlow` for the
step from the regularized family `J_ε b` to `b`, and `uniqMomentCount` for the moment/component
count. Depends on `(d, ⌊m⌋, q, C_W, γ_W)` and on nothing else — **not** on `ε`, not on `t`. -/
def bgConst (d : ℕ) (P : LDParameters d) (q C_W gamma : ℝ) : ℝ :=
  peetreConst q * uniqFieldConst d P q C_W gamma * CJlow d q * uniqMomentCount d P

/-- **The quadratic term's constant.** `bgConst`'s factors, times the outer `S_ε`'s `N_m·Γ_{⌊m⌋}`
(`Limit.xlowNorm_sepsMoment_le`) and the inner `𝒟ₜ S_ε`'s `N_m·#α·d·(1+⌊m⌋)·(C_1(ε) + Γ_{⌊m⌋})`
(`Limit.xlowNorm_dtMoment_sepsMoment_le`).

**This is the only constant in Layer D that depends on `ε`**, through
`Limit.sepsGainConst 1 ε = O(1/ε)`, and it does so for one reason: the inner `𝒟ₜ S_ε`. -/
def quadConst (d : ℕ) (P : LDParameters d) (q ε C_W gamma : ℝ) : ℝ :=
  ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * Nonlinear.GammaConst d (Nat.floor P.m)
    * peetreConst q * uniqFieldConst d P q C_W gamma * CJlow d q
    * (((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) * uniqMomentCount d P
        * (sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m)))

/-- **The right-hand side's constant**, the sum of the two terms'. -/
def rhsConst (d : ℕ) (P : LDParameters d) (q ε C_W gamma : ℝ) : ℝ :=
  bgConst d P q C_W gamma + quadConst d P q ε C_W gamma

theorem bgConst_nonneg (d : ℕ) (P : LDParameters d) (hqm : d < 2 * Nat.floor P.m) {q : ℝ}
    (hq : q0Admissible P q) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma) :
    0 ≤ bgConst d P q C_W gamma := by
  have h1 : (0 : ℝ) ≤ peetreConst q := peetreConst_nonneg q
  have h2 : (0 : ℝ) ≤ uniqFieldConst d P q C_W gamma :=
    uniqFieldConst_nonneg d P hqm hq hCW hgam
  have h3 : (0 : ℝ) ≤ CJlow d q := CJlow_nonneg d hq.pos.le
  have h4 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  rw [bgConst]
  positivity

theorem quadConst_nonneg (d : ℕ) (P : LDParameters d) (hqm : d < 2 * Nat.floor P.m) {q : ℝ}
    (hq : q0Admissible P q) (ε : ℝ) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma) :
    0 ≤ quadConst d P q ε C_W gamma := by
  have h1 : (0 : ℝ) ≤ peetreConst q := peetreConst_nonneg q
  have h2 : (0 : ℝ) ≤ uniqFieldConst d P q C_W gamma :=
    uniqFieldConst_nonneg d P hqm hq hCW hgam
  have h3 : (0 : ℝ) ≤ CJlow d q := CJlow_nonneg d hq.pos.le
  have h4 : (0 : ℝ) ≤ uniqMomentCount d P := uniqMomentCount_nonneg d P
  have h5 : (0 : ℝ) ≤ ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ Nonlinear.GammaConst d (Nat.floor P.m) :=
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have h7 : (0 : ℝ) ≤ sepsGainConst 1 ε + Nonlinear.GammaConst d (Nat.floor P.m) := by
    have := sepsGainConst_nonneg 1 ε
    linarith
  rw [quadConst]
  positivity

/-! ## The field factor, once -/

/-- The pure-arithmetic step behind both items: the two mode-sum bounds of a field factor
recombine into `(1+t)^{q}·C_field·C_Jlow·‖b‖`, because `(√2⟨t⟩)^{q} ≤ (√2)^{q}(1+t)^{q}` and
`(1+t)^{q} ≥ 1`. Stated over plain reals so that the inequality is visible and `linarith`-checkable
rather than buried in a five-factor `nlinarith`. -/
theorem field_factor_le {FS FL CJ S X Z T R : ℝ}
    (hFS : 0 ≤ FS) (hFL : 0 ≤ FL) (hCJ : 0 ≤ CJ) (hS : 0 ≤ S) (hX : 0 ≤ X)
    (hT : 1 ≤ T) (hZ : Z ≤ R * T) :
    FS * CJ * X + Z * (FL * CJ * X) * S ≤ T * (FS + R * FL * S) * CJ * X := by
  have h1 : FS * CJ * X ≤ T * (FS * CJ * X) := le_mul_of_one_le_left (by positivity) hT
  have h2 : Z * (FL * CJ * X) * S ≤ R * T * (FL * CJ * X) * S :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hZ (by positivity : (0 : ℝ) ≤ FL * CJ * X)) hS
  linarith

/-- **The regularized field's two mode sums, in terms of `‖b‖_{X_low(q)}`.**

`Limit.bareField_modeSums` at the family `α ↦ J_ε b_α` — legitimate because
`Limit.fieldCoeff_eq_bareFieldCoeff` is `rfl`, so the regularized field *is* the bare field of the
regularized family — composed with `Limit.xlowNorm_Jeps_le`, which pays one factor `C_Jlow d q` to
get back to `b` itself.

This is the one place the `Jeps`-side hypotheses are consumed, and both items below call it. -/
theorem regField_modeSums_le (P : LDParameters d) (hqm : d < 2 * Nat.floor P.m) {q : ℝ}
    (hq : q0Admissible P q) {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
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
    (t : ℝ) (j : Fin d) :
    (Summable fun l : LatticeVec d => ‖fieldCoeff ε W (b 0) t l j‖)
      ∧ (∑' l : LatticeVec d, ‖fieldCoeff ε W (b 0) t l j‖)
          ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma * CJlow d q
              * xlowNorm P q (fun α => mixedCoeffUncurry (b α))
      ∧ (Summable fun l : LatticeVec d =>
          (latticeBracket l ^ q * ‖fieldCoeff ε W (b 0) t l j‖) ^ 2)
      ∧ Real.sqrt (∑' l : LatticeVec d,
            (latticeBracket l ^ q * ‖fieldCoeff ε W (b 0) t l j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q C_W gamma * CJlow d q
              * xlowNorm P q (fun α => mixedCoeffUncurry (b α)) := by
  have hq0 : (0 : ℝ) ≤ q := hq.pos.le
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdhalf : (d : ℝ) / 2 < q := by
    have h := hq.lt_of_dim
    linarith
  have hside : (d : ℝ) / 2 < q + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero]
    linarith
  have hFS0 : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q C_W gamma :=
    fieldSumConst_nonneg hqm hCW hside
  have hFL0 : (0 : ℝ) ≤ fieldL2Const d (Nat.floor P.m) q C_W gamma :=
    fieldL2Const_nonneg d (Nat.floor P.m) hqm hCW
  have hJ := xlowNorm_Jeps_le P hq hε hε1 le_rfl b hbfib hbfin
  have hmode := bareField_modeSums P hqm hq hCW hgam W hW (fun α => Jeps ε (b α))
    (isVelocityMomentFamilyOn_of_full _ hJvel) hJreg hJL2 hJfin t j
  refine ⟨hmode.1, ?_, hmode.2.2.1, ?_⟩
  · refine le_trans hmode.2.1 (le_trans (mul_le_mul_of_nonneg_left hJ hFS0) (le_of_eq ?_))
    ring
  · refine le_trans hmode.2.2.2 (le_trans (mul_le_mul_of_nonneg_left hJ hFL0) (le_of_eq ?_))
    ring

end

end Limit

end LandauDamping
