import LandauDamping.Limit.EpsilonLimit.HkmClass.PairLicense
import LandauDamping.Limit.BareCancel.License

/-!
# R9 Stage 2e — `Limit.UnregDiffLicense`, **constructed**, and the exact class-order enlargement

`Limit.unregDiffLicense_of_class` derives the ten `Limit.ShearSummable` fields of
`Limit.UnregDiffLicense` from two class memberships and leaves exactly one hypothesis:
`Limit.CancelLicense` at the difference.  `Limit/BareCancel/License.lean` now derives that too —
symmetrically, at the bare field, with no Gevrey and no `ε`-limit fact — from a **decaying**
pointwise envelope of the datum,

    ⟨k, η⟩^{2q₀ + 1 + 2ρ} · ‖ĥ_α(t, k, η)‖  ≤  S ,        d < ρ .

This module supplies that envelope from class-shaped data, and in doing so measures the gap
precisely.

## The measurement, which is this packet's headline number

`Limit.UnregClass` carries three *order-dependent* fields — `hL2` (the fibre `L²` datum, at
`p_mid = q₀ + d + 1`), `hfin` and `hbound` (finiteness and size, at `p_mid`).  Their `q₀` forms are
the derived `hL2low`/`hfin0`/`hbound0`, and `Limit.UnregClassAtOrder` below is exactly those three
fields read at an arbitrary order `σ`: the class gives `UnregClassAtOrder … q₀`
(`Limit.UnregClass.atOrder_q0`) and nothing stronger, because the Sobolev sup trace spends `d + 1`
orders of the `L²` datum and `p_mid` is only `d + 1` above `q₀`.

`Limit.UnregClassAtOrder.envBound_moment` turns that predicate at order `σ` into the pointwise
envelope at order `σ`, for **any** member and at every retained moment.  So the envelope the
cancellation licence needs is available exactly when the class's three order-dependent fields hold
at

    σ  =  2q₀ + 1 + 2ρ ,        ρ > d ,          e.g.  σ = 2q₀ + 2d + 3 ,

i.e. when the class's `hL2` sits at `pmidOf σ d = 2q₀ + 3d + 4` rather than at `q₀ + d + 1`.
**That is the whole of the remaining gap in `MATH-P15a-uniqueness-assembly` residual (a): a
class-parameter enlargement of a fixed, computed size, with no new estimate and nothing
solution-specific.**  It is carried here as an explicit hypothesis rather than performed as an edit
to the landed `UnregClass`, so that the number is visible and the landed structure is untouched;
see the register entry for the decision.

## Why the enlargement is satisfiable, and where

At the `ε` limit every polynomial-order `L²`, finiteness and size datum is free, at **every** order
simultaneously, by domination of the Gevrey bound
(`Limit/EpsilonLimit/HkmClass/MomentL2.lean`); and at the stationary zero-mode witness the three
fields are *hypotheses on an arbitrary datum* — `Limit.unregClass_of_zeroMode` takes
`hbL2`/`hbfin`/`hbbound` as inputs — so raising `σ` changes only what that datum must satisfy.
So enlarging `σ` narrows the class without emptying it.  **That is the only place
Gevrey is ever mentioned in this chain, and it is on the membership side, never inside the
uniqueness argument.**

## Interval and regime

The horizon `Set.Icc 0 T` wherever a size bound is read, every real time where only regularity is;
every reduced multi-index `|α| ≤ n` with `n + q ≤ ⌊P.m⌋` and `d < 2q`; every lattice mode and every
velocity frequency.  The envelope constant `C_sup(d, q, 0, 0, σ)·M` and its doubling for the
difference are bound outside every quantifier over `t`, `α`, `k`, `η`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, the analytic licences of `eq:P15a-exact-cancel`.
Register entries `MATH-P15a-uniqueness-assembly` (residual (a)),
`MATH-R9-limit-class-membership` (item (b3)), `DEBT-P19-mid-order-class`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

section AtOrder

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma sigma : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-! ## The class's three order-dependent fields, at an arbitrary order -/

/-- **The three order-dependent fields of `Limit.UnregClass`, read at an arbitrary Sobolev order
`σ`.**

`hL2`, `hfin` and `hbound` are the only fields of the class whose statement moves when its internal
order parameter moves; everything else (the parameter admissibility, the potential's decay, the
conjugate symmetries, `hareg`) is order-free.  Isolating them makes the enlargement this packet
measures a single named object rather than a diff against a landed structure.

`Limit.UnregClass.atOrder_q0` is the instance the class supplies outright.  The instance the
exact-cancellation licence needs is the same predicate at `σ = 2q₀ + 1 + 2ρ`, `ρ > d`.

Faithfulness: exact (a naming of three landed class fields at a variable order; no source
label). -/
structure UnregClassAtOrder (P : LDParameters d) (W : LatticeVec d → ℂ) (T M sigma : ℝ)
    (U : UnregProfileSolution P W) : Prop where
  /-- Fibrewise weighted `L²` integrability of every retained moment, at the weight
  `pmidOf σ d = σ + d + 1` — the `d + 1` above `σ` being what the Sobolev sup trace spends. -/
  hL2 : ∀ (t : ℝ) (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (pmidOf sigma d) 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2)
  /-- Finiteness of the weighted coefficient square at the order `σ`. -/
  hfin : ∀ (t : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight sigma) (mixedCoeffUncurry (U.a t α)) ≠ ⊤
  /-- The size bound at the order `σ`, uniformly on the horizon. -/
  hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xlowNorm P sigma (fun α => mixedCoeffUncurry (U.a t α)) ≤ M

/-- **The class supplies its own order-`q₀` instance**, and this is the exact sense in which the
enlargement is "the same three fields, at a higher order". -/
theorem UnregClass.atOrder_q0 (CU : UnregClass P W q0 T M C_W gamma N U) :
    UnregClassAtOrder P W T M q0 U where
  hL2 := fun t k α hα => CU.hL2mid t k α hα
  hfin := fun t α hα => CU.hfin0 t α hα
  hbound := fun t ht => CU.hbound0 t ht

/-- **The class supplies its own instance at the enlarged threshold `σ_𝒰 = 2q₀ + 2d + 3`**, since
2026-09-06 — `hL2` is the field verbatim, and `hfin`/`hbound` are one monotonicity step below the
field's own order `pmidOf σ_𝒰 d`.

This is what `DEBT-R9-class-order-enlargement` priced and this packet takes, and it is why
`Limit.unregDiffLicense_of_classes` below carries no `UnregClassAtOrder` hypothesis at all.

Faithfulness: exact (a projection of three landed class fields; no source label). -/
theorem UnregClass.atOrder_uniqSigma (CU : UnregClass P W q0 T M C_W gamma N U) :
    UnregClassAtOrder P W T M (uniqSigma q0 d) U where
  hL2 := fun t k α hα => CU.hL2 t k α hα
  hfin := fun t α hα => CU.hfinSigma t α hα
  hbound := fun t ht => CU.hboundSigma t ht

/-- The same instance spelled in the shape `Limit.cancelLicense_of_envBound` reads it, at the
concrete admissible `ρ = d + 1` — the smallest choice at which `d < ρ` is a theorem. -/
theorem UnregClass.atOrder_enlarged (CU : UnregClass P W q0 T M C_W gamma N U) :
    UnregClassAtOrder P W T M (2 * q0 + 1 + 2 * ((d : ℝ) + 1)) U := by
  rw [← uniqSigma_eq_rho q0 d]
  exact CU.atOrder_uniqSigma

/-! ## The pointwise envelope at the order the data sits at -/

/-- **The uniform pointwise envelope of a class member's retained moments, at the data's own
order.**

    ⟨k,η⟩^{σ}·‖â_β(t, k, η)‖  ≤  C_sup(d, q, 0, 0, σ)·M ,   |β| + q ≤ ⌊P.m⌋ , d < 2q , t ∈ [0,T].

`Limit.UnregClass.envBound_moment` is the `σ = q₀` case (`UnregClass.atOrder_q0`); the whole point
of stating it at a variable `σ` is that the decay the exact-cancellation licence needs is *this*
statement at a larger `σ`, and at nothing else.  The regularity slots are class fields read
verbatim and are order-free: `hvel` truncated, `UnregClass.hareg`, `UnregProfileSolution.measFibre`.

Faithfulness: exact (`lem:P11-sup` read at a class member and a variable order; no source
label). -/
theorem UnregClassAtOrder.envBound_moment (CU : UnregClass P W q0 T M C_W gamma N U)
    (D : UnregClassAtOrder P W T M sigma U)
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ sigma * ‖U.a t beta k eta‖ ≤ Csup d q 0 0 sigma * M := by
  have htrace := sobolevWeight_mul_norm_moment_le_xlowNorm_of_le P (q0 := sigma) (q := q)
    (N := Nat.floor P.m + 2) hq (U.a t)
    (isVelocityMomentFamilyOn_of_full _ (U.hvel t)) (CU.hareg t)
    (fun α _ => U.measFibre t α)
    (fun α hα k' => D.hL2 t k' α hα) (fun α hα => D.hfin t α hα) hbeta (by omega) k eta
  rw [sobolevWeight_apply] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left (D.hbound t ht) (Csup_pos d q hq 0 0 sigma).le)

/-- **The difference of two members carries the same envelope, doubled.**  Nothing is re-traced,
and the statement is symmetric in the pair. -/
theorem envBound_diff_moment_atOrder (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    (D : UnregClassAtOrder P W T M sigma U) (D' : UnregClassAtOrder P W T M sigma U')
    {q : ℕ} (hq : d < 2 * q) {beta : Fin d → ℕ} (hbeta : (∑ i, beta i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k eta ^ sigma * ‖(U.a t beta - U'.a t beta) k eta‖
      ≤ 2 * (Csup d q 0 0 sigma * M) := by
  have h1 := D.envBound_moment CU hq hbeta ht k eta
  have h2 := D'.envBound_moment CU' hq hbeta ht k eta
  have hb : (0 : ℝ) ≤ mixedBracket k eta ^ sigma :=
    Real.rpow_nonneg (mixedBracket_nonneg k eta) sigma
  have hsub : (U.a t beta - U'.a t beta) k eta = U.a t beta k eta - U'.a t beta k eta := rfl
  have htri : ‖U.a t beta k eta - U'.a t beta k eta‖
      ≤ ‖U.a t beta k eta‖ + ‖U'.a t beta k eta‖ := norm_sub_le _ _
  rw [hsub]
  nlinarith [mul_le_mul_of_nonneg_left htri hb]

end AtOrder

/-! ## `Limit.CancelLicense` at the pair, derived -/

section PairCancel

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma rho : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-- **`Limit.CancelLicense` at a pair of class members, derived** — the last of
`Limit.UnregDiffLicense`'s twelve slots to fall.

Every hypothesis is class data except `D`/`D'`, which are the class's own three order-dependent
fields at the enlarged order `σ = 2q₀ + 1 + 2ρ`; see the module docstring for why that number and
nowhere else.  The field's `ℓ¹` lattice mass is `UnregClass.summable_bareFieldCoeff`, the datum's
fibre measurability is `Limit.diff_measFibre`, and the envelope is
`Limit.envBound_diff_moment_atOrder`.

Faithfulness: exact (`Limit.CancelLicense`, derived at the unregularized pair; no source label). -/
theorem cancelLicense_diff_of_class (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (hrho : (d : ℝ) < rho)
    (D : UnregClassAtOrder P W T M (2 * q0 + 1 + 2 * rho) U)
    (D' : UnregClassAtOrder P W T M (2 * q0 + 1 + 2 * rho) U')
    {q : ℕ} (hq : d < 2 * q) {alpha : Fin d → ℕ}
    (halpha : (∑ i, alpha i) + q ≤ Nat.floor P.m)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    CancelLicense q0 t (bareFieldCoeff W (U'.a t 0) t) (U.a t alpha - U'.a t alpha) :=
  cancelLicense_of_envBound
    (S := 2 * (Csup d q 0 0 (2 * q0 + 1 + 2 * rho) * M))
    CU.hq0.pos.le hrho (CU'.summable_bareFieldCoeff t)
    (fun k => diff_measFibre t alpha k U U')
    (fun k eta => envBound_diff_moment_atOrder CU CU' D D' hq halpha ht k eta)

end PairCancel

/-! ## The pair-level licence bundle, with no remaining hypothesis -/

section Licence

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma rho : ℝ} {N : ℕ}
  {U U' : UnregProfileSolution P W}

/-- **`Limit.UnregDiffLicense` constructed from class data alone**, on the reduced moment range of
`Limit.momentOrderParameters P n hn`.

`Limit.unregDiffLicense_of_class` left `Limit.CancelLicense` as its one hypothesis; this discharges
it by `Limit.cancelLicense_diff_of_class`, so the bundle of twelve analytic licences that
`thm:P15a-uniqueness`'s assembly threads is now a **theorem** about any two members of the class,
symmetric in the pair, with no Gevrey, no regularization and no `ε`-limit fact anywhere in the
derivation.

What it costs, and it is the only thing it costs: the two members must satisfy
`Limit.UnregClassAtOrder` at `σ = 2q₀ + 1 + 2ρ` with `ρ > d`, which is `Limit.UnregClass`'s own
three order-dependent fields at a higher fixed order.

Faithfulness: weaker: the moment range is the reduced `|α| ≤ n` of
`Limit.momentOrderParameters P n hn` rather than the class's own `|α| ≤ ⌊P.m⌋` — the Sobolev sup
trace costs `q > d/2` velocity moments, so the pointwise envelope exists only on `|α| + q ≤ ⌊P.m⌋`
— and the two `Limit.UnregClassAtOrder` hypotheses are the class's `hL2`/`hfin`/`hbound` at the
enlarged order `2q₀ + 1 + 2ρ` rather than at `p_mid`, which `Limit.UnregClass` does not carry. -/
theorem unregDiffLicense_of_class_atOrder (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U') (hrho : (d : ℝ) < rho)
    (D : UnregClassAtOrder P W T M (2 * q0 + 1 + 2 * rho) U)
    (D' : UnregClassAtOrder P W T M (2 * q0 + 1 + 2 * rho) U')
    {n q : ℕ} (hq : d < 2 * q) (hbudget : n + q ≤ Nat.floor P.m) (hn : (d : ℝ) / 2 < (n : ℝ)) :
    UnregDiffLicense (momentOrderParameters P n hn) W q0 T
      (U.reindex (P' := momentOrderParameters P n hn))
      (U'.reindex (P' := momentOrderParameters P n hn)) := by
  refine unregDiffLicense_of_class CU CU' hq hbudget hn ?_
  intro t ht alpha halpha
  have hdeg : (∑ i, alpha i) ≤ n := by rwa [mem_multiIndexLeDeg] at halpha
  exact cancelLicense_diff_of_class CU CU' hrho D D' hq (by omega) ht

/-- **`Limit.UnregDiffLicense` from two class memberships and nothing else** — the twelve analytic
licences that `thm:P15a-uniqueness`'s assembly threads, as an unconditional theorem about any two
members of `Limit.UnregClass`, symmetric in the pair.

This is `Limit.unregDiffLicense_of_class_atOrder` with its two `Limit.UnregClassAtOrder`
hypotheses discharged by `Limit.UnregClass.atOrder_enlarged`, which is possible because the class
now carries its three order-dependent fields at `σ_𝒰 = 2q₀ + 2d + 3` (`Limit.uniqSigma`) — the
enlargement `DEBT-R9-class-order-enlargement` priced and this packet takes.  No Gevrey, no
regularization and no `ε`-limit fact appears anywhere in the derivation.

Faithfulness: weaker: the moment range is the reduced `|α| ≤ n` of
`Limit.momentOrderParameters P n hn` rather than the class's own `|α| ≤ ⌊P.m⌋`, because the Sobolev
sup trace costs `q > d/2` velocity moments and the pointwise envelope therefore exists only on
`|α| + q ≤ ⌊P.m⌋`. -/
theorem unregDiffLicense_of_classes (CU : UnregClass P W q0 T M C_W gamma N U)
    (CU' : UnregClass P W q0 T M C_W gamma N U')
    {n q : ℕ} (hq : d < 2 * q) (hbudget : n + q ≤ Nat.floor P.m) (hn : (d : ℝ) / 2 < (n : ℝ)) :
    UnregDiffLicense (momentOrderParameters P n hn) W q0 T
      (U.reindex (P' := momentOrderParameters P n hn))
      (U'.reindex (P' := momentOrderParameters P n hn)) :=
  unregDiffLicense_of_class_atOrder (rho := (d : ℝ) + 1) CU CU' (lt_add_one _)
    CU.atOrder_enlarged CU'.atOrder_enlarged hq hbudget hn

end Licence

end

end Limit

end LandauDamping
