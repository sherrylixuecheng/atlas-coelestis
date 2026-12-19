import LandauDamping.Limit.CauchyRepair.FieldXlow
import LandauDamping.Limit.CauchyRepair.DiffFamily
import LandauDamping.Base.FieldTrace.FiberSobolev.Wq2Aggregate

/-!
# `cor:P15-field-appl` — the ε-uniform mode sums for the **regularized** field

`lem:P15-field` is stated in the source for an arbitrary coefficient field `u`, and
`cor:P15-field-appl` reads it off at `u := J^♭_ε f_ε`. This file lands that reading, in the two
shapes every consumer of `prop:P15-cauchy` uses:

* `fieldCoeff_l1_le_xlowNorm` — the unweighted `ℓ¹_k` mode sum of `Ê_ε[a₀](t,·)_j`;
* `fieldCoeff_l2_weighted_le_xlowNorm` — its `ℓ²_k(⟨k⟩^{q_0})` mode sum;
* `fieldCoeff_sub_l1_le_xlowNorm`, `fieldCoeff_sub_l2_weighted_le_xlowNorm` — the same two at a
  **difference** of two data, which is what makes the Grönwall coefficient of `prop:P15-cauchy`
  quadratic in `‖h‖_{X_low}` rather than `O(M)`.

**In every one of the four, `ε` occurs only as the positivity hypothesis `0 < ε`: the constant is
`ε`-free.** That is the whole point — `prop:P15-cauchy` compares two solutions at `ε ≠ ε'` and its
constants may not depend on either.

## Why the heat average and the mode cutoff cost nothing

The regularized trace is `bareTrace (Jeps ε (a 0)) t k = Π_ε(k)·(Θ_ε * â₀(k,·))(t·k)`, and the
bound it has to satisfy — `lem:P15-field` Step 2, the hypothesis `htrace` of
`bareFieldCoeff_mode_sum_le_of_trace` — is

    ⟨k⟩^{P}·‖trace(k)‖ ≤ C_sup(d,q,P)·∑_{|α| ≤ q} √(fibre L² mass of a_α at k) .

For the **bare** trace this is `fiber_sup_le_moment_sum` at the moving point `η = t·k`. For the
regularized one it is the same fact *at every `η`*, averaged:
`fiber_sup_le_moment_sum` is pointwise in `η` rather than an `sSup`, and
`⟨k⟩ ≤ ⟨k,ξ⟩` (`Background.latticeBracket_le_mixedBracket`), so the bound
`⟨k⟩^{P}‖â₀(k,ξ)‖ ≤ C_sup·S(k)` holds for **every** `ξ`. A convolution against a nonnegative
unit-mass kernel cannot exceed a uniform bound on its argument
(`norm_Jeps_le_of_forall_le`: `Θ_ε ≥ 0`, `∫Θ_ε = 1`, `|Π_ε| ≤ 1`), so the same bound survives the
average, with **the same constant and no `ε`**. Evaluating at `η = t·k` is
`trace_bound_Jeps`.

Everything after Step 2 — the symbol bound, the `k`-Cauchy–Schwarz, the lattice series — is
already `ε`-free and is reused verbatim through the `_of_trace` forms of
`Limit/FieldModeSum.lean` and `Limit/CauchyRepair/FieldXlow.lean`. No estimate is re-derived here.

## Interval and regime

Every `ε > 0`, every `t ∈ ℝ` (no sign condition), every component `j`, no horizon. The parameter
side conditions are the landed ones: `d < 2⌊m⌋` (the sup-embedding idiom for `ass:P01-params`'s
`m > d/2` at integer order), `q0Admissible P q0` and `1 ≤ γ_W`, with the sharp strict lattice
condition inherited from `fieldSumConst_summable` — see `bareFieldCoeff_l1_le_xlowNorm`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

variable {d : ℕ}

/-! ## The regularizer against a uniform fibre bound -/

/-- **A convolution against `Θ_ε` cannot exceed a uniform bound on its argument.**

    (∀ ξ, ‖â(k,ξ)‖ ≤ S)  ⟹  ‖Ĵ^♭_ε a(k,η)‖ ≤ S ,   every `η`, every `ε > 0`.

`Θ_ε ≥ 0` has unit mass (`integral_thetaepsHeat`) and `Π_ε` is `{0,1}`-valued
(`Pieps_le_one`), so the regularizer is an average and averaging is a contraction on `L^∞`.

`hint` is the integrability of the fibre integrand at the single point `η` — supplied in every
application by `integrable_thetaepsHeat_mul_fiber` (Hölder `L²·L² ⊆ L¹`).

Regime: every `ε > 0`, every `k` and `η`; no regularity, no `S3Reg` and no Sobolev embedding. -/
theorem norm_Jeps_le_of_forall_le {ε : ℝ} (hε : 0 < ε) (a : MixedCoeffField d d)
    (k : LatticeVec d) {S : ℝ} (hS : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖a k ξ‖ ≤ S)
    {η : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ)) :
    ‖Jeps ε a k η‖ ≤ S := by
  have hS0 : (0 : ℝ) ≤ S := le_trans (norm_nonneg _) (hS 0)
  have hth : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε (η - ξ)) :=
    (integrable_thetaepsHeat hε).comp_sub_left η
  have hmaj : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖(thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖ ≤ thetaepsHeat ε (η - ξ) * S := by
    intro ξ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (thetaepsHeat_nonneg hε (η - ξ))]
    exact mul_le_mul_of_nonneg_left (hS ξ) (thetaepsHeat_nonneg hε (η - ξ))
  have hintegral :
      ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖ ≤ S := by
    calc ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖
        ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), ‖(thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), thetaepsHeat ε (η - ξ) * S :=
          integral_mono hint.norm (hth.mul_const S) hmaj
      _ = S := by
          rw [integral_mul_const, integral_sub_left_eq_self
            (fun w : EuclideanSpace ℝ (Fin d) => thetaepsHeat ε w) volume η,
            integral_thetaepsHeat hε, one_mul]
  calc ‖Jeps ε a k η‖
      = Pieps ε k
          * ‖∫ ξ : EuclideanSpace ℝ (Fin d), (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ‖ := by
        rw [Jeps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Pieps_nonneg ε k)]
    _ ≤ 1 * S := mul_le_mul (Pieps_le_one ε k) hintegral (norm_nonneg _) zero_le_one
    _ = S := one_mul S

/-- **Finding F1's whole content.** The regularizer is a contraction for the *lattice*-bracket
weight against the *mixed*-bracket weight:

    (∀ ξ, ⟨k,ξ⟩^{P}‖â(k,ξ)‖ ≤ S)  ⟹  ⟨k⟩^{P}‖Ĵ^♭_ε a(k,η)‖ ≤ S ,   every `η`, every `ε > 0`.

The mixed bracket dominates the lattice one (`Background.latticeBracket_le_mixedBracket`), so the
hypothesis gives the uniform fibre bound `‖â(k,ξ)‖ ≤ S/⟨k⟩^{P}` that
`norm_Jeps_le_of_forall_le` consumes; the constant `S` is returned undamaged.

**The heat average and the mode cutoff cost literally nothing**, which is why the regularized
field mode sums below carry the same constants as the bare ones.

Regime: every `ε > 0`, every `P ≥ 0` (spent on `⟨k⟩^P ≤ ⟨k,ξ⟩^P`), every `k` and `η`. -/
theorem latticeBracket_rpow_mul_norm_Jeps_le {ε Pw : ℝ} (hε : 0 < ε) (hPw : 0 ≤ Pw)
    (a : MixedCoeffField d d) (k : LatticeVec d) {S : ℝ}
    (hS : ∀ ξ : EuclideanSpace ℝ (Fin d), mixedBracket k ξ ^ Pw * ‖a k ξ‖ ≤ S)
    {η : EuclideanSpace ℝ (Fin d)}
    (hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (thetaepsHeat ε (η - ξ) : ℂ) * a k ξ)) :
    latticeBracket k ^ Pw * ‖Jeps ε a k η‖ ≤ S := by
  have hbpos : (0 : ℝ) < latticeBracket k ^ Pw :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)) Pw
  have hptw : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖a k ξ‖ ≤ S / latticeBracket k ^ Pw := by
    intro ξ
    rw [le_div_iff₀ hbpos]
    refine le_trans ?_ (hS ξ)
    have hmono : latticeBracket k ^ Pw ≤ mixedBracket k ξ ^ Pw :=
      Real.rpow_le_rpow (latticeBracket_nonneg k)
        (Background.latticeBracket_le_mixedBracket k ξ) hPw
    calc ‖a k ξ‖ * latticeBracket k ^ Pw
        = latticeBracket k ^ Pw * ‖a k ξ‖ := mul_comm _ _
      _ ≤ mixedBracket k ξ ^ Pw * ‖a k ξ‖ :=
          mul_le_mul_of_nonneg_right hmono (norm_nonneg _)
  calc latticeBracket k ^ Pw * ‖Jeps ε a k η‖
      ≤ latticeBracket k ^ Pw * (S / latticeBracket k ^ Pw) :=
        mul_le_mul_of_nonneg_left (norm_Jeps_le_of_forall_le hε a k hptw hint) hbpos.le
    _ = S := by field_simp

/-! ## `lem:P15-field` Step 2 at the regularized trace -/

/-- **`lem:P15-field` Step 2, for the regularized trace, with the bare constant.**

    ⟨k⟩^{P}·‖Ĵ^♭_ε a₀(k, tk)‖ ≤ C_sup(d,q,P)·∑_{|α| ≤ q} √(fibre L² mass of a_α at k) .

Compare `Limit.bracket_rpow_mul_norm_bareTrace_le`, the same statement at the bare trace: **the
constant is identical and `ε` does not appear.** `fiber_sup_le_moment_sum` is pointwise in the
velocity frequency, so it holds at every `ξ` and not merely at the moving point `η = t·k`; the
regularizer then averages those bounds without enlarging them
(`latticeBracket_rpow_mul_norm_Jeps_le`), and the result is read at `η = t·k`.

`hint` is fibre integrability against `Θ_ε`, which `Jeps` needs to be the intended object at all
— supplied in applications by `integrable_thetaepsHeat_mul_fiber`.

Regime: every `ε > 0`, every `P ≥ 0`, every `t ∈ ℝ` and every `k`; `d < 2q` is the sup-embedding
threshold of `fiber_sup_le_moment_sum`. -/
theorem trace_bound_Jeps {ε Pw : ℝ} (hε : 0 < ε) (hPw : 0 ≤ Pw) {q : ℕ} (hq : d < 2 * q)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d q) a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight Pw 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight Pw 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε (η - ξ) : ℂ) * a 0 k ξ))
    (t : ℝ) (k : LatticeVec d) :
    latticeBracket k ^ Pw * ‖bareTrace (Jeps ε (a 0)) t k‖
      ≤ Csup d q 0 0 Pw * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k) := by
  have hfib : ∀ ξ : EuclideanSpace ℝ (Fin d),
      mixedBracket k ξ ^ Pw * ‖a 0 k ξ‖
        ≤ Csup d q 0 0 Pw * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq Pw (a α) k) := by
    intro ξ
    have h := fiber_sup_le_moment_sum_on q hq (le_refl (0 : ℝ)) zero_le_one a hvel hreg k
      (hL2 k) ξ
    simpa only [fibreSq, sobolevGevreyWeight_zero_zero, sobolevWeight_apply] using h
  exact latticeBracket_rpow_mul_norm_Jeps_le hε hPw (a 0) k hfib
    (hint k (t • latticeToEuclidean k))

/-! ## `cor:P15-field-appl`(a) — the two mode sums at the regularized field -/

/-- **`eq:P15a-aniso-sup` at the regularized field** (`cor:P15-field-appl`(a)): the unweighted
`ℓ¹_k` mode sum of `Ê_ε[a₀](t,·)_j` is controlled by the `X_low` norm of the velocity-moment
family, **with a constant that does not depend on `ε`, `t` or the horizon**:

    ∑_k ‖Ê_ε[a₀](t,k)_j‖ ≤ fieldSumConst d ⌊m⌋ 0 q₀ C_W γ_W · ‖a‖_{X_low} .

`bareFieldCoeff_l1_le_xlowNorm_of_trace` at `b := J^♭_ε a₀`, through the `rfl` bridge
`fieldCoeff_eq_bareFieldCoeff`, with Step 2 discharged by `trace_bound_Jeps`.

Faithfulness: exact — the source's `lem:P15-field` is stated for an arbitrary datum `u` and
`cor:P15-field-appl`(a) reads it at `u := J_ε f_ε`, which is exactly this. The landed bare twin's
divergence rows carry over unchanged (the added `hq : d < 2⌊m⌋`, and the sup-norm half of
`eq:P15a-aniso-sup` not being restated); see `bareFieldCoeff_l1_le_xlowNorm`. -/
theorem fieldCoeff_l1_le_xlowNorm (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 : ℝ} (hq0 : q0Admissible P q0)
    {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight q0 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (a α)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε (η - ξ) : ℂ) * a 0 k ξ))
    (t : ℝ) (j : Fin d) :
    Summable (fun k : LatticeVec d => ‖fieldCoeff ε W (a 0) t k j‖)
      ∧ ∑' k : LatticeVec d, ‖fieldCoeff ε W (a 0) t k j‖
          ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) :=
  bareFieldCoeff_l1_le_xlowNorm_of_trace P hq hq0 hCW hgam W hW a (Jeps ε (a 0)) hL2 hfin t j
    (fun k => trace_bound_Jeps hε hq0.pos.le hq a hvel hreg hL2 hint t k)

/-- **`eq:P15a-aniso-Hq0` at the regularized field** (`cor:P15-field-appl`(a)): the
`ℓ²_k(⟨k⟩^{q_0})` mode sum of `Ê_ε[a₀](t,·)_j`, again with an `ε`-free constant:

    √(∑_k (⟨k⟩^{q_0}‖Ê_ε[a₀](t,k)_j‖)²) ≤ fieldL2Const d ⌊m⌋ q₀ C_W γ_W · ‖a‖_{X_low} .

`bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace` at `b := J^♭_ε a₀`, with Step 2 discharged by
`trace_bound_Jeps`.

Faithfulness: as the landed bare twin's row. The source states `eq:P15a-aniso-Hq0` as a bound on
`‖𝓕[h](t)‖_{H^{q_0}_{z,v}}`, which is `+∞` for every nonzero field (register entry
`MATH-P15a-aniso-Hq0`); the Lean statement is the source's own Step-4 intermediate bound on the
`ℓ²_k(⟨k⟩^{q_0})` mode sum, which is what every consumer uses. -/
theorem fieldCoeff_l2_weighted_le_xlowNorm (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 : ℝ} (hq0 : q0Admissible P q0)
    {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a)
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight q0 0 0 k ξ * ‖a α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (a α)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (thetaepsHeat ε (η - ξ) : ℂ) * a 0 k ξ))
    (t : ℝ) (j : Fin d) :
    Summable (fun k : LatticeVec d =>
        (latticeBracket k ^ q0 * ‖fieldCoeff ε W (a 0) t k j‖) ^ 2)
      ∧ Real.sqrt (∑' k : LatticeVec d,
            (latticeBracket k ^ q0 * ‖fieldCoeff ε W (a 0) t k j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry (a α)) :=
  bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace P hq hCW hgam W hW a (Jeps ε (a 0)) hL2 hfin t j
    (fun k => trace_bound_Jeps hε hq0.pos.le hq a hvel hreg hL2 hint t k)

/-! ## `cor:P15-field-appl`(b) — the same two at a difference of data -/

/-- **The regularized field difference is the field of the difference.** `FieldTrace.fieldCoeff_sub`
packaged pointwise at the moment family's zero index, which is the shape the two difference bounds
below consume. The hypotheses are exactly the ones the Bochner split of `Jeps` needs. -/
theorem fieldCoeff_zero_sub {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (a a' : (Fin d → ℕ) → MixedCoeffField d d)
    (hma : ∀ k : LatticeVec d, AEStronglyMeasurable (a 0 k) volume) (hLa : MixedCoeffL2 (a 0))
    (hma' : ∀ k : LatticeVec d, AEStronglyMeasurable (a' 0 k) volume) (hLa' : MixedCoeffL2 (a' 0))
    (t : ℝ) (k : LatticeVec d) (j : Fin d) :
    fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j
      = fieldCoeff ε W ((a - a') 0) t k j := by
  have h : fieldCoeff ε W (a 0 - a' 0) t k = fieldCoeff ε W (a 0) t k - fieldCoeff ε W (a' 0) t k :=
    fieldCoeff_sub hε W hma hLa hma' hLa' t k
  have hz : (a - a') 0 = a 0 - a' 0 := rfl
  rw [hz, h, Pi.sub_apply]

/-- **`eq:P15a-aniso-sup` at a difference of regularized fields** (`cor:P15-field-appl`(b)):

    ∑_k ‖Ê_ε[a₀](t,k)_j − Ê_ε[a'₀](t,k)_j‖ ≤ C · ‖a − a'‖_{X_low} .

`fieldCoeff_l1_le_xlowNorm` at the family `a − a'`, after `fieldCoeff_zero_sub` turns the
difference of the fields into the field of the difference.

**This is what makes the Grönwall coefficient of `prop:P15-cauchy` quadratic in `‖h‖_{X_low}`
rather than `O(M)`** — exactly as `MATH-P15a-uniqueness-assembly`'s note (a) records for the bare
twin. The hypotheses are stated *at the difference family* because that is where
`Limit/CauchyRepair/DiffFamily.lean` supplies them (`isVelocityMomentFamily_sub`, `S3RegX_sub`,
`integrable_weight_norm_sq_sub`, `weightedCoeffSq_sub_ne_top`); the four `MixedCoeffL2`/
measurability slots are the Bochner split of `Jeps` and are needed at `a` and `a'` separately.

Faithfulness: exact. -/
theorem fieldCoeff_sub_l1_le_xlowNorm (P : LDParameters d) (hq : d < 2 * Nat.floor P.m)
    {q0 : ℝ} (hq0 : q0Admissible P q0)
    {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a a' : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (a - a'))
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * (a - a') 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖(a - a') α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry ((a - a') α)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * (a - a') 0 k ξ))
    (hma : ∀ k : LatticeVec d, AEStronglyMeasurable (a 0 k) volume) (hLa : MixedCoeffL2 (a 0))
    (hma' : ∀ k : LatticeVec d, AEStronglyMeasurable (a' 0 k) volume) (hLa' : MixedCoeffL2 (a' 0))
    (t : ℝ) (j : Fin d) :
    Summable (fun k : LatticeVec d =>
        ‖fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j‖)
      ∧ ∑' k : LatticeVec d, ‖fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j‖
          ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry ((a - a') α)) := by
  have hpt : ∀ k : LatticeVec d,
      ‖fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j‖
        = ‖fieldCoeff ε W ((a - a') 0) t k j‖ := fun k => by
    rw [fieldCoeff_zero_sub hε W a a' hma hLa hma' hLa' t k j]
  obtain ⟨hsum, hle⟩ := fieldCoeff_l1_le_xlowNorm P hq hq0 hCW hgam W hW (a - a') hvel hreg
    hL2 hfin hε hint t j
  exact ⟨hsum.congr fun k => (hpt k).symm, by rw [tsum_congr hpt]; exact hle⟩

/-- **`eq:P15a-aniso-Hq0` at a difference of regularized fields** (`cor:P15-field-appl`(b)):

    √(∑_k (⟨k⟩^{q_0}‖Ê_ε[a₀](t,k)_j − Ê_ε[a'₀](t,k)_j‖)²) ≤ C · ‖a − a'‖_{X_low} .

`fieldCoeff_l2_weighted_le_xlowNorm` at the family `a − a'`, after `fieldCoeff_zero_sub`. See
`fieldCoeff_sub_l1_le_xlowNorm` for the hypothesis discussion and
`fieldCoeff_l2_weighted_le_xlowNorm` for the faithfulness note.

Faithfulness: as the landed bare twin's row (`MATH-P15a-aniso-Hq0`). -/
theorem fieldCoeff_sub_l2_weighted_le_xlowNorm (P : LDParameters d)
    (hq : d < 2 * Nat.floor P.m) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {C_W gamma : ℝ} (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (a a' : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (a - a'))
    (hreg : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * (a - a') 0 k (xToEuclidean ζ)))
    (hL2 : ∀ k : LatticeVec d, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight q0 0 0 k ξ * ‖(a - a') α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry ((a - a') α)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε)
    (hint : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η - ξ) : ℂ) * (a - a') 0 k ξ))
    (hma : ∀ k : LatticeVec d, AEStronglyMeasurable (a 0 k) volume) (hLa : MixedCoeffL2 (a 0))
    (hma' : ∀ k : LatticeVec d, AEStronglyMeasurable (a' 0 k) volume) (hLa' : MixedCoeffL2 (a' 0))
    (t : ℝ) (j : Fin d) :
    Summable (fun k : LatticeVec d =>
        (latticeBracket k ^ q0
          * ‖fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j‖) ^ 2)
      ∧ Real.sqrt (∑' k : LatticeVec d,
            (latticeBracket k ^ q0
              * ‖fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j‖) ^ 2)
          ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma
              * xlowNorm P q0 (fun α => mixedCoeffUncurry ((a - a') α)) := by
  have hpt : ∀ k : LatticeVec d,
      (latticeBracket k ^ q0
          * ‖fieldCoeff ε W (a 0) t k j - fieldCoeff ε W (a' 0) t k j‖) ^ 2
        = (latticeBracket k ^ q0 * ‖fieldCoeff ε W ((a - a') 0) t k j‖) ^ 2 := fun k => by
    rw [fieldCoeff_zero_sub hε W a a' hma hLa hma' hLa' t k j]
  obtain ⟨hsum, hle⟩ := fieldCoeff_l2_weighted_le_xlowNorm P hq hq0 hCW hgam W hW (a - a') hvel
    hreg hL2 hfin hε hint t j
  exact ⟨hsum.congr fun k => (hpt k).symm, by rw [tsum_congr hpt]; exact hle⟩

end Limit

end LandauDamping
