import LandauDamping.Limit.Existence.HiSetup

/-!
# P20b Layer I4, part 3 — the parameter package of the graded Duhamel integrand

Blueprint item 23, and the general-`β` time-continuity it needs (risk **R-A3**). This is the single
hypothesis package that `CoordSobolev.contDiff_intervalIntegral_of_iteratedCoordDerivX_bound` (item
3) and `CoordSobolev.iteratedCoordDerivX_intervalIntegral` (item 5) consume, assembled once so that
Layer I5 never re-derives it.

## Why this is a file of its own

The blueprint targets item 23 at `Limit/Existence/HiClass.lean`. It is landed here instead, one
import above, for two reasons and neither is mathematical: `HiClass.lean` is already at the
one-idea-per-file size band (`AGENTS.md`), and the package is naturally stated at a
`Limit.PicardSetupHi` — the object items 26–30 and 36 all carry — which lives in `HiSetup.lean` and
therefore cannot be mentioned from `HiClass.lean`. Nothing else about item 23 changed: the
declaration is still `Limit.RegIterHi.paramPackage`, in the `Limit.RegIterHi` namespace, with the
three conjuncts the blueprint lists.

## The three conjuncts, and where each comes from

1. **`ContDiff ℝ ∞` of every integrand fibre** — the landed `Limit.contDiff_regProfileRhsZero_fibre`
   at `hsm`, per time in the integration range.
2. **`ContinuousOn` in the time of every `∂_η^β` of the integrand** — item 12 rewrites `∂_η^β` as
   `i^{|β|}·regProfileRhs … β`, and then this is the **general-`β`** analogue of
   `Existence/Continuity.lean`'s `Limit.continuousOn_regProfileRhsZero_time`. That analogue is
   risk R-A3 and is the bulk of this file.
3. **A derivative bound uniform on the range, indexed by the total order** — item 12 again, then
   item 10's envelope (`Limit.envBound_regProfileRhs`), then `Limit.one_le_mixedBracket_rpow` to
   drop the weight, then `Limit.rhsMomentEnvConst_le_of_order` to collapse the multi-index constant
   to the total order.

## R-A3: what actually generalizes, and what had to be rewritten

The blueprint's assessment is confirmed: `Limit.RegIterZero.continuousOn_comp`'s `hlip`+`hfib`
decomposition generalizes verbatim — it is already landed at index `β` as
`Limit.RegIterHi.continuousOn_comp`, and it is the only nontrivial input. What did **not**
generalize is `Existence/Continuity.lean`'s two `continuousOn_*_time` lemmas: both are
hard-specialized to `α = 0`, `continuousOn_regBg_time` through `Limit.gradVCoeff_zero_apply` and
`continuousOn_regQuad_time` through the collapse `regQuadMoment ε W t b 0 = regQuad ε W t (b 0)`.
The generalization here is a **strict** one and is shorter than the landed pair, because factoring
the shear out first (`Limit.continuousOn_shearDot_time`) removes the duplicated `Finset`-sum
bookkeeping the two landed proofs each carry:

* `Limit.continuousOn_shearDot_time` — one lemma for both terms, with the sheared family a free
  time-dependent parameter. `Limit.regBg` *is* a `shearDot` by definition, and `Limit.regQuadMoment`
  is a Leibniz sum of `shearDot`s with time-independent coefficients.
* the streaming symbol is handled by `Limit.continuousOn_dtSymbol_path`, which needs **no**
  `Nonlinear.dtSymbol_shift`: along a continuous frequency path the symbol is continuous in the time
  for its own reasons, whatever the path. The landed order-`0` proof routes through `dtSymbol_shift`
  because it wants the symbol `ℓ`-independent for the *estimate*; continuity does not need that.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every `0 ≤ r`, every `W`. The
continuity lemmas are stated on the window `Set.Icc (t0 - r) (t0 + r)`; the package is stated on
`Set.uIcc t0 t` for a `t` in that window, reached by the landed `Limit.uIcc_subset_window` (the
retired `uIcc_zero_subset_Icc` must not be cited). The derivative bound's absolute slot keeps the
horizon `T`, reached from window membership through `Limit.abs_le_of_mem_window`, per blueprint §2's
absolute/elapsed role table.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`. Item 23 is a helper of
the existence proof and carries no source label; the mathematical content it packages is
`eq:reg-profile`'s right-hand side, which is labelled at items 10 and 12.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Continuity along a shear path, at a general multi-index -/

/-- The shear path `s ↦ η − s·ℓ` is continuous on any set. Named because every lemma below
instantiates the `φ` of `Limit.RegIterHi.continuousOn_comp` at it. -/
theorem continuousOn_shearPath (η : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) (A : Set ℝ) :
    ContinuousOn (fun s : ℝ => η - s • latticeToEuclidean l) A :=
  (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn

/-- **The streaming symbol is continuous in the time along any continuous frequency path.**

`dtSymbol s m ξ j = i·(ξ − s·m)_j` is jointly continuous in `(s, ξ)`, so no shear-invariance is
needed here — unlike the landed order-`0` estimate, which routes through
`Nonlinear.dtSymbol_shift` in order to make the symbol independent of the summation mode.

Faithfulness: exact (helper). -/
theorem continuousOn_dtSymbol_path {A : Set ℝ} (m : LatticeVec d) (j : Fin d)
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun s : ℝ => Nonlinear.dtSymbol s m (φ s) j) A := by
  have heq : (fun s : ℝ => Nonlinear.dtSymbol s m (φ s) j)
      = fun s : ℝ => Complex.I * (((φ s - s • latticeToEuclidean m) j : ℝ) : ℂ) := by
    funext s
    rw [Nonlinear.dtSymbol_apply]
  rw [heq]
  refine continuousOn_const.mul ?_
  have hproj : Continuous fun ξ : EuclideanSpace ℝ (Fin d) => ((ξ j : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hpath : ContinuousOn (fun s : ℝ => φ s - s • latticeToEuclidean m) A :=
    hφ.sub (continuous_id.smul continuous_const).continuousOn
  exact hproj.comp_continuousOn hpath

/-- The regularizing symbol's velocity derivative is continuous along any continuous frequency
path: `∂_η^γ σ_ε(m, ·)` is `C^∞` (`CoordSobolev.contDiff_euclidCoordDerivFamily` off
`Nonlinear.contDiff_sepsSymbol`). -/
theorem continuousOn_sepsDerivSymbol_path {A : Set ℝ} (ε : ℝ) (γ : Fin d → ℕ) (m : LatticeVec d)
    {φ : ℝ → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun s : ℝ => ((Nonlinear.sepsDerivSymbol ε γ m (φ s) : ℝ) : ℂ)) A := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin d) =>
      ((Nonlinear.sepsDerivSymbol ε γ m ξ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (CoordSobolev.contDiff_euclidCoordDerivFamily γ
        (Nonlinear.contDiff_sepsSymbol (n := d) ε m)).continuous
  exact hc.comp_continuousOn hφ

/-! ## The shear product, with a time-dependent sheared family -/

/-- **The shear product against the regularized field is continuous in the time**, for *any*
time-dependent sheared family whose own shifted fibres are.

This is the common skeleton of `Existence/Continuity.lean`'s two `continuousOn_*_time` lemmas, with
the sheared family made a parameter. `Limit.regBg` is literally a `Limit.shearDot`, and
`Limit.regQuadMoment` is a Leibniz sum of `shearDot`s with time-independent coefficients, so both
terms of `eq:reg-profile` are instances at every multi-index.

Faithfulness: exact (helper). -/
theorem continuousOn_shearDot_time {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    (u : ℝ → Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hu : ∀ (l : LatticeVec d) (j : Fin d),
      ContinuousOn (fun s => u s j (k - l) (η - s • latticeToEuclidean l))
        (Set.Icc (t0 - r) (t0 + r))) :
    ContinuousOn (fun s => shearDot s (fieldCoeff ε W (c s) s) (u s) k η)
      (Set.Icc (t0 - r) (t0 + r)) := by
  classical
  have heq : (fun s => shearDot s (fieldCoeff ε W (c s) s) (u s) k η)
      = fun s => ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          fieldCoeff ε W (c s) s l j * u s j (k - l) (η - s • latticeToEuclidean l) := by
    funext s
    exact shearDot_eq_finsetSum_of_support s (regModes (d := d) hε) (fieldCoeff ε W (c s) s)
      (fun l hl j => fieldCoeff_eq_zero_of_not_mem_regModes hε W (c s) s hl j) (u s) k η
  rw [heq]
  exact continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_fieldCoeff_time hε hq0 W hc l j).mul (hu l j)

/-- **The background term is continuous in the time at every multi-index.**

The strict generalization of the landed `Limit.continuousOn_regBg_time`, which is stated only at
`gradVCoeff f0 0` because its proof rewrites by `Limit.gradVCoeff_zero_apply`. Here the sheared
family is any family with continuous fibres, which `Limit.MomentData.hf0contAll` supplies at every
index.

Faithfulness: exact (helper). -/
theorem continuousOn_regBg_time_gen {ε q0 S L t0 r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L t0 r c)
    (g : Fin d → MixedCoeffField d d)
    (hg : ∀ (j : Fin d) (m : LatticeVec d), Continuous (g j m)) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s => regBg ε W s (c s) g k η) (Set.Icc (t0 - r) (t0 + r)) := by
  have hkey : ContinuousOn
      (fun s => shearDot s (fieldCoeff ε W (c s) s) ((fun _ : ℝ => g) s) k η)
      (Set.Icc (t0 - r) (t0 + r)) := by
    refine continuousOn_shearDot_time hε hq0 W hc (fun _ : ℝ => g) k η fun l j => ?_
    exact (hg j (k - l)).comp_continuousOn (continuousOn_shearPath η l _)
  exact hkey

/-! ## The regularized symbol's moment, along the shear -/

/-- **`S_ε`'s moment is continuous in the time along a continuous frequency path.**

A `Finset.Iic` sum of products: the Leibniz coefficient and `(−i)^{|γ|}` are constants, the symbol
factor is `Limit.continuousOn_sepsDerivSymbol_path`, and the data factor is
`Limit.RegIterHi.continuousOn_comp` at the *lower* index `δ − γ`. **This is where `hlip` is spent**,
and it is why `Limit.RegIterHi` carries it as a field.

Faithfulness: exact (helper). -/
theorem continuousOn_sepsMoment_momentOf {q0 t0 r : ℝ} {S L : ℕ → ℝ}
    {c : ℝ → MixedCoeffField d d} (hc : RegIterHi q0 S L t0 r c) (hq0 : 0 ≤ q0) (ε : ℝ)
    (δ : Fin d → ℕ) (m : LatticeVec d) {φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ (Set.Icc (t0 - r) (t0 + r))) :
    ContinuousOn (fun s => sepsMoment ε (momentOf c s) δ m (φ s))
      (Set.Icc (t0 - r) (t0 + r)) := by
  classical
  have heq : (fun s => sepsMoment ε (momentOf c s) δ m (φ s))
      = fun s => ∑ γ ∈ Finset.Iic δ,
          ((∏ j, Nat.choose (δ j) (γ j) : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
            * ((Nonlinear.sepsDerivSymbol ε γ m (φ s) : ℝ) : ℂ)
            * momentOf c s (δ - γ) m (φ s) := rfl
  rw [heq]
  refine continuousOn_finsetSum _ fun γ _ => ?_
  exact (continuousOn_const.mul
    (continuousOn_sepsDerivSymbol_path ε γ m hφ)).mul (hc.continuousOn_comp hq0 (δ - γ) m hφ)

/-- **The streaming bracket of `S_ε`'s moment is continuous in the time along a continuous
frequency path.** Two summands: the symbol times the moment at `δ`, and the multi-index coefficient
times the moment at `δ − e_j`.

Faithfulness: exact (helper). -/
theorem continuousOn_dtMoment_sepsMoment_momentOf {q0 t0 r : ℝ} {S L : ℕ → ℝ}
    {c : ℝ → MixedCoeffField d d} (hc : RegIterHi q0 S L t0 r c) (hq0 : 0 ≤ q0) (ε : ℝ)
    (δ : Fin d → ℕ) (j : Fin d) (m : LatticeVec d) {φ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ (Set.Icc (t0 - r) (t0 + r))) :
    ContinuousOn (fun s => dtMoment s (sepsMoment ε (momentOf c s)) δ j m (φ s))
      (Set.Icc (t0 - r) (t0 + r)) := by
  have heq : (fun s => dtMoment s (sepsMoment ε (momentOf c s)) δ j m (φ s))
      = fun s => Nonlinear.dtSymbol s m (φ s) j * sepsMoment ε (momentOf c s) δ m (φ s)
          + ((δ j : ℕ) : ℂ) * sepsMoment ε (momentOf c s) (δ - Pi.single j 1) m (φ s) := by
    funext s
    rw [dtMoment_apply]
  rw [heq]
  refine ContinuousOn.add ?_ ?_
  · exact (continuousOn_dtSymbol_path m j hφ).mul
      (continuousOn_sepsMoment_momentOf hc hq0 ε δ m hφ)
  · exact continuousOn_const.mul
      (continuousOn_sepsMoment_momentOf hc hq0 ε (δ - Pi.single j 1) m hφ)

/-- **The quadratic term is continuous in the time at every multi-index.**

The general-`β` analogue of the landed `Limit.continuousOn_regQuad_time`, which reaches only
`β = 0` through the collapse `regQuadMoment ε W t b 0 = regQuad ε W t (b 0)`. The outer Leibniz sum
has time-independent coefficients (its symbol factor is read at the *outer* frequency `(k, η)`,
which no shear touches), so every summand is `Limit.continuousOn_shearDot_time` at the streaming
bracket of the inner moment.

Faithfulness: exact (helper). -/
theorem continuousOn_regQuadMoment_time {ε q0 t0 r : ℝ} {S L : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d}
    (hc : RegIterHi q0 S L t0 r c) (β : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s => regQuadMoment ε W s (momentOf c s) β k η)
      (Set.Icc (t0 - r) (t0 + r)) := by
  classical
  have heq : (fun s => regQuadMoment ε W s (momentOf c s) β k η)
      = fun s => ∑ γ ∈ Finset.Iic β,
          ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, γ j)
            * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)
            * shearDot s (fieldCoeff ε W (momentOf c s 0) s)
                (dtMoment s (sepsMoment ε (momentOf c s)) (β - γ)) k η := rfl
  rw [heq]
  refine continuousOn_finsetSum _ fun γ _ => ?_
  refine continuousOn_const.mul ?_
  have hzero : (fun s => shearDot s (fieldCoeff ε W (momentOf c s 0) s)
        (dtMoment s (sepsMoment ε (momentOf c s)) (β - γ)) k η)
      = fun s => shearDot s (fieldCoeff ε W (c s) s)
        (dtMoment s (sepsMoment ε (momentOf c s)) (β - γ)) k η := by
    funext s
    rw [momentOf_zero]
  rw [hzero]
  refine continuousOn_shearDot_time hε hq0 W hc.toRegIterZero
    (fun s => dtMoment s (sepsMoment ε (momentOf c s)) (β - γ)) k η fun l j => ?_
  exact continuousOn_dtMoment_sepsMoment_momentOf hc hq0 ε (β - γ) j (k - l)
    (continuousOn_shearPath η l _)

/-- **Blueprint item 23's continuity half, at every multi-index** — the general-`β` counterpart of
the landed `Limit.continuousOn_regProfileRhsZero_time`, which is risk R-A3.

Both terms, assembled off `Limit.regProfileRhs_apply` and `Limit.momentOf_zero`.

Faithfulness: exact (helper). -/
theorem continuousOn_regProfileRhs_time {ε q0 t0 r : ℝ} {S L : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (W : LatticeVec d → ℂ) {c : ℝ → MixedCoeffField d d}
    (hc : RegIterHi q0 S L t0 r c) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), Continuous (f0 γ m)) (β : Fin d → ℕ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η)
      (Set.Icc (t0 - r) (t0 + r)) := by
  have heq : (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η)
      = fun s => -(regBg ε W s (c s) (gradVCoeff f0 β) k η)
          - regQuadMoment ε W s (momentOf c s) β k η := by
    funext s
    rw [regProfileRhs_apply, momentOf_zero]
  rw [heq]
  have hg : ∀ (j : Fin d) (m : LatticeVec d), Continuous (gradVCoeff f0 β j m) := by
    intro j m
    have hfun : gradVCoeff f0 β j m
        = fun ξ => Complex.I * ((ξ j : ℝ) : ℂ) * f0 β m ξ
            + ((β j : ℕ) : ℂ) * f0 (β - Pi.single j 1) m ξ := by
      funext ξ
      exact gradVCoeff_apply f0 β j m ξ
    rw [hfun]
    refine Continuous.add ?_ (continuous_const.mul (hf0 (β - Pi.single j 1) m))
    exact (continuous_const.mul
      (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul (hf0 β m)
  exact (continuousOn_regBg_time_gen hε hq0 W hc.toRegIterZero (gradVCoeff f0 β) hg k η).neg.sub
    (continuousOn_regQuadMoment_time hε hq0 W hc β k η)

/-! ## The uniform derivative bound, indexed by the total order -/

/-- **The order-indexed derivative bound of `eq:reg-profile`'s right-hand side** — the `B : ℕ → ℝ`
that items 3 and 5 take, read at the total order.

    Bmom(n) = Top(T)·Ŝ(n) + Low(T, n)·Ŝ(n − 1) .

Exactly the right-hand side of `Limit.momentBudget_ball`'s conclusion, so that item 28's ball
estimate closes with no arithmetic between the two.

Faithfulness: exact (a definition). -/
def rhsMomentBound (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ) (Sf0 Sh : ℕ → ℝ) (n : ℕ) : ℝ :=
  rhsMomentTop d hε q0 T C_W S0 * Sh n + rhsMomentLow d hε q0 T C_W S0 Sf0 n * Sh (n - 1)

theorem rhsMomentBound_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} {Sf0 Sh : ℕ → ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n) (hSh : ∀ n, 0 ≤ Sh n)
    (n : ℕ) : 0 ≤ rhsMomentBound d hε q0 T C_W S0 Sf0 Sh n :=
  add_nonneg (mul_nonneg (rhsMomentTop_nonneg d hε hT hCW hS0) (hSh n))
    (mul_nonneg (rhsMomentLow_nonneg d hε hT hCW hS0 hSf0 n) (hSh _))

namespace PicardSetupHi

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- **The Duhamel integrand's order-indexed envelope at the setup's own budget.** This is the
output class's Lipschitz budget in blueprint item 28 — exactly as at order `0`, *the output's
Lipschitz constant does not depend on the input's*, which is why one `L` serves. -/
def rhsBound (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) : ℕ → ℝ :=
  rhsMomentBound d P.hbase.hε q0 T C_W S0 Sf0 P.budget

theorem rhsBound_nonneg (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (n : ℕ) : 0 ≤ P.rhsBound n :=
  rhsMomentBound_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS P.hdata.sf0_nonneg
    P.budget_nonneg n

/-- **The datum's budget is dominated by the solution's, at every order** — the graded counterpart
of the landed `Limit.PicardSetup.sin_le`, read off the ball inequality by dropping its nonnegative
elapsed term. -/
theorem sin_le_budget (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    Sin n ≤ P.budget n := by
  have hball := P.budget_ball n
  have hTop : (0 : ℝ) ≤ rhsMomentTop d P.hbase.hε q0 T C_W S0 :=
    rhsMomentTop_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
  have hLow : (0 : ℝ) ≤ rhsMomentLow d P.hbase.hε q0 T C_W S0 Sf0 n :=
    rhsMomentLow_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS P.hdata.sf0_nonneg n
  have hbn : (0 : ℝ) ≤ P.budget n := P.budget_nonneg n
  have hbn' : (0 : ℝ) ≤ P.budget (n - 1) := P.budget_nonneg (n - 1)
  have hr : (0 : ℝ) ≤ r := P.hbase.hr
  nlinarith [hball, mul_nonneg hTop hbn, mul_nonneg hLow hbn']

end PicardSetupHi

/-! ## The graded integrand's envelope and integrability -/

namespace RegIterHi

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin L : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} {c : ℝ → MixedCoeffField d d}

/-- **The Duhamel integrand's envelope at order `β`, read at the total order.**

Item 10 (`Limit.envBound_regProfileRhs`) at the graded class's own data, then the collapse
`Limit.rhsMomentEnvConst_le_of_order` from the multi-index constant to `Limit.rhsMomentBound` at
`∑ j, β j`. Item 23's third conjunct is this with the weight dropped, and item 28's ball estimate is
this fed to `Limit.envBound_intervalIntegral`; landing it once is what keeps the two consistent.

**Role check (blueprint §2):** `|s| ≤ T` is reached from window membership by
`Limit.abs_le_of_mem_window`, so every constant here is at the **absolute** horizon. No elapsed
factor appears.

Faithfulness: exact (helper). -/
theorem envBound_regProfileRhs_momentOf
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (hc : RegIterHi q0 P.budget L t0 r c) {s : ℝ} (hs : s ∈ Set.Icc (t0 - r) (t0 + r))
    (β : Fin d → ℕ) :
    EnvBound q0 (rhsMomentBound d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, β j))
      (regProfileRhs ε W f0 s (momentOf c s) β) := by
  have hsT : |s| ≤ T := abs_le_of_mem_window P.hbase.hwin hs
  have hb0 : EnvBound q0 S0 (momentOf c s 0) := by
    have h := hc.henv s hs 0
    rw [MomentData.sum_zero_multiIndex d, P.budget_zero] at h
    exact h
  have hR0 : ∀ γ : Fin d → ℕ,
      0 ≤ Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1) := fun γ =>
    mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (P.budget_nonneg _)
  have hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 →
      sepsMomentEnv d (γ - Pi.single i 1) (fun δ => P.budget (∑ j, δ j))
        ≤ Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1) := fun γ i hi =>
    sepsMomentEnv_sub_single_le d P.budget_monotone P.budget_nonneg γ i hi
  have henv : EnvBound q0
      (rhsMomentEnvConst d P.hbase.hε q0 T C_W S0 Sf0 (fun γ => P.budget (∑ j, γ j))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1)) β)
      (regProfileRhs ε W f0 s (momentOf c s) β) :=
    envBound_regProfileRhs P.hbase.hε P.hbase.hq0 hsT P.hbase.hCW P.hbase.hgam W P.hbase.hW
      P.hdata.hf0mono P.hdata.hf0env (hc.henv s hs) hb0 hR0 hR β
  refine henv.mono ?_
  rw [rhsMomentBound]
  exact rhsMomentEnvConst_le_of_order d P.hbase.hε (q0 := q0) (Sf0 := Sf0) (Sh := P.budget)
    P.hbase.hT P.hbase.hCW.le P.hbase.hS P.hdata.sf0_nonneg P.budget_monotone P.budget_nonneg
    P.hone β

/-- **The Duhamel integrand at order `β` is interval-integrable on every window sub-interval.**

Continuity on the compact `Set.uIcc t0 t` (`Limit.continuousOn_regProfileRhs_time`) and nothing
else. The graded counterpart of the landed `Limit.intervalIntegrable_regProfileRhsZero`, which
`Limit.envBound_intervalIntegral_sub`'s two integrability slots consume.

Faithfulness: exact (helper). -/
theorem intervalIntegrable_regProfileRhs_momentOf (hε : 0 < ε) (hq0 : 0 ≤ q0) (hr : 0 ≤ r)
    (W : LatticeVec d → ℂ) {S : ℕ → ℝ} (hc : RegIterHi q0 S L t0 r c)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0 : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), Continuous (f0 γ m)) (β : Fin d → ℕ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    IntervalIntegrable (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η) volume t0 t :=
  ContinuousOn.intervalIntegrable
    ((continuousOn_regProfileRhs_time hε hq0 W hc hf0 β k η).mono (uIcc_subset_window hr ht))

end RegIterHi

/-! ## Item 23 — the package -/

namespace RegIterHi

/-- **Blueprint item 23 — the hypothesis package of the graded Duhamel integrand, assembled once.**

For a graded iterate `c` in the class at the setup's own budget, and any time `t` of the window, the
three facts that
`CoordSobolev.contDiff_intervalIntegral_of_iteratedCoordDerivX_bound` (item 3) and
`CoordSobolev.iteratedCoordDerivX_intervalIntegral` (item 5) ask of the integrand
`s ↦ regProfileRhsZero ε W f⁰ s (c s) k (·)` on the integration range `Set.uIcc t0 t`:

1. every fibre is `C^∞`;
2. every `∂_η^β` of it is continuous in the time;
3. every `∂_η^β` of it is bounded by `Limit.rhsMomentBound` at the total order `∑ j, β j`, uniformly
   on the range and in the frequency.

The range sits inside the window by the landed `Limit.uIcc_subset_window` (**not** the retired
`uIcc_zero_subset_Icc`), and the bound's absolute slot is reached from window membership by
`Limit.abs_le_of_mem_window` — blueprint §2's absolute/elapsed table, checked by hand here because a
green build cannot check it.

Faithfulness: exact (helper). -/
theorem paramPackage {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {L : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    {c : ℝ → MixedCoeffField d d} (hc : RegIterHi q0 P.budget L t0 r c)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) :
    (∀ s ∈ Set.uIcc t0 t,
        ContDiff ℝ ∞ (fun ζ : X d => regProfileRhsZero ε W f0 s (c s) k (xToEuclidean ζ)))
      ∧ (∀ (β : Fin d → ℕ) (ζ : X d), ContinuousOn
          (fun s => CoordSobolev.iteratedCoordDerivX β
            (fun z : X d => regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z)) ζ)
          (Set.uIcc t0 t))
      ∧ (∀ β : Fin d → ℕ, ∀ s ∈ Set.uIcc t0 t, ∀ ζ : X d,
          ‖CoordSobolev.iteratedCoordDerivX β
              (fun z : X d => regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z)) ζ‖
            ≤ rhsMomentBound d P.hbase.hε q0 T C_W S0 Sf0 P.budget (∑ j, β j)) := by
  have hsub : Set.uIcc t0 t ⊆ Set.Icc (t0 - r) (t0 + r) := uIcc_subset_window P.hbase.hr ht
  -- the identification, at every time of the range: item 12 at sample time `u := s`
  have hid : ∀ s ∈ Set.uIcc t0 t, ∀ β : Fin d → ℕ,
      CoordSobolev.iteratedCoordDerivX β
          (fun z : X d => regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z))
        = fun ζ : X d => Complex.I ^ (∑ i, β i)
            * regProfileRhs ε W f0 s (momentOf c s) β k (xToEuclidean ζ) := by
    intro s hs β
    exact iteratedCoordDerivX_regProfileRhsZero_momentOf P.hbase.hε W s s c
      (hc.hsm s (hsub hs)) P.hdata.hf0vel P.hdata.hf0sm β k
  refine ⟨fun s hs => ?_, fun β ζ => ?_, fun β s hs ζ => ?_⟩
  · exact contDiff_regProfileRhsZero_fibre P.hbase.hε W s P.hdata.hf0sm (c s)
      (hc.hsm s (hsub hs)) k
  · -- item 12, then the general-`β` time continuity, restricted to the range
    have hcong : Set.EqOn
        (fun s => CoordSobolev.iteratedCoordDerivX β
          (fun z : X d => regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z)) ζ)
        (fun s => Complex.I ^ (∑ i, β i)
          * regProfileRhs ε W f0 s (momentOf c s) β k (xToEuclidean ζ)) (Set.uIcc t0 t) := by
      intro s hs
      exact congrFun (hid s hs β) ζ
    refine ContinuousOn.congr ?_ hcong
    refine continuousOn_const.mul ?_
    refine ContinuousOn.mono ?_ hsub
    exact continuousOn_regProfileRhs_time P.hbase.hε P.hbase.hq0 W hc
      P.hdata.hf0contAll β k (xToEuclidean ζ)
  · -- item 12, then item 10's envelope, then the collapse to the total order
    rw [hid s hs β]
    have hnorm := (envBound_regProfileRhs_momentOf P hc (hsub hs) β).norm_le P.hbase.hq0 k
      (xToEuclidean ζ)
    have hI : ‖Complex.I ^ (∑ i, β i)
        * regProfileRhs ε W f0 s (momentOf c s) β k (xToEuclidean ζ)‖
          = ‖regProfileRhs ε W f0 s (momentOf c s) β k (xToEuclidean ζ)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    rw [hI]
    exact hnorm

end RegIterHi

end

end Limit

end LandauDamping
