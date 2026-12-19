import LandauDamping.Limit.GlobalData.Solution

/-!
# P23 Layer G — the two window-uniform budgets the `GlobalData13` assembly needs

Blueprint items G2 and G2′ of `_formalization/p23_globaldata_assembly.blueprint.md`. Both are the
same move, made once for the Gevrey envelope and once for the polynomial one:

> `Limit.exists_regProfileSolution_globalData13_unconditional` delivers its two envelopes with
> constants that move with the time — the Gevrey one through `Limit.gevUpgradeRadius P tau` and
> `Limit.gevFamilyConst … tau …`, the polynomial one through `Limit.barrierHi … (glueIndex t) …`.
> Every consumer downstream of a *time integral* needs one constant for a whole window `[0, T]`.

## Why this is not a monotonicity argument

The obvious route is to bound the horizon-graded constant by its value at the largest horizon,
which needs `Limit.barrierHi` to be monotone in `σ`. **No such theorem is landed**, and none is
needed: the horizon slot is not a real but the *covering index* `Limit.glueIndex t = ⌈|t|⌉₊`, a
natural number, and on `Set.Icc 0 T` it ranges over the **finite** set `Finset.range (⌈T⌉₊ + 1)`.
A `Finset.sup'` over that finite range dominates every value it takes, with no monotonicity in the
horizon anywhere (`DEC-P22-layerA-gevrey-constant-graded`, restated 2026-08-30 with this route).

The only genuine estimate left is in the *time* slot, which is not finite: `Limit.gevFamilyConst`
is affine in `|tau|` with a nonnegative slope (`Limit.gevRhsConst_nonneg`), so evaluating it at the
window's right endpoint dominates it on the window. That is `Limit.gevFamilyConst_mono_time`.

## Why the radius has to be freed first

`Limit.gevUpgradeRadius P tau = (3·λ₁ + λ(tau))/4` **moves with `tau`**, so the landed envelope is
a `Limit.GevBound` at a different radius at every time and no single `GevBound` covers a window —
not for constant reasons, for radius reasons. P23 item G1 (`Limit.gevBound_momentOf_glue_graded_at`,
`Limit/Existence/Gevrey/ClosureGlobalHi.lean`) frees that radius into a bound variable, and its
propagated conclusion on `Limit.exists_regProfileSolution_globalData13_unconditional` is exactly
this module's `hgrad` hypothesis. Here the radius is fixed **once** at
`Limit.gevWindowRadius P`, which is admissible at every `tau ≥ 0` because the constraint
`lam' < P.lam1` does not depend on `tau` at all.

## The declarations

* `Limit.gevFamilyConst_mono_time` — the affine-in-`|t|` comparison, the module's only estimate.
* `Limit.gevWindowConst`, `Limit.gevWindowConst_nonneg`, `Limit.le_gevWindowConst` — the Gevrey
  window constant and its two facts.
* `Limit.envWindowConst`, `Limit.one_le_envWindowConst`, `Limit.le_envWindowConst` — the same for
  the polynomial budget. Its positivity is `1 ≤ ·`, inherited from `Limit.barrierHi`'s own `max 1`
  clamp at order `0`.
* `Limit.gevWindow_of_solution` (G2) — the window-uniform Gevrey envelope.
* `Limit.envWindow_of_solution` (G2′) — the window-uniform polynomial budget, which is
  `Limit.volterra_hprofile_of_solution_of_envBound`'s `hSloc` slot at order `0`.

## Interval and regime

`Set.Icc 0 T` for the Gevrey envelope and `{s : |s| ≤ T}` for the budget, at **every** real `T` —
negative `T` is admitted and gives a vacuous (Gevrey) or still-true (budget) statement. Every `d`,
every `0 < ε`, every `q₀`, `C_W`, `γ`, `N_in`, every budget pair `S_{f⁰}`, `S_in`; the truncated
range `multiIndexLeDeg d ⌊P.m⌋`; the Gevrey exponent `P.s`.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34/H35/H36 of
`thm:P13-main` as transcribed in `LandauDamping/Gevrey/GlobalClosure/Data.lean`, for the shape the
consumers ask of a Gevrey envelope;
`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`, for the a-priori
budget whose horizon grading is what has to be uniformized.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- The covering-index range `Finset.range (⌈T⌉₊ + 1)` is nonempty — it contains `0`. Named so
that the two window constants below can both be `Finset.sup'`s over it.

Faithfulness: exact (helper; no source label). -/
theorem nonempty_range_ceil_succ (T : ℝ) : (Finset.range (Nat.ceil T + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

/-! ## The one estimate: the Gevrey constant is affine in the time slot -/

/-- **`Limit.gevFamilyConst` is monotone in `|t|`.**

`gevFamilyConst … t B = ∑_{α} (G_in + |t| · gevRhsConst … α)` and every `gevRhsConst` in that sum
is nonnegative (`Limit.gevRhsConst_nonneg`), so the sum grows with `|t|`. This is the whole reason
a window-uniform Gevrey constant exists at all: the *horizon* slot is handled by finiteness of the
glue index, and the *time* slot by this comparison.

Interval and regime: every `T ≥ 0` in the horizon slot, `0 ≤ C_W`, `0 ≤ S₀`, `0 ≤ G_{f⁰}`,
`0 < Pp.s`, `lam' < Pp.lam1`, and a pointwise-nonnegative budget `B`.

Faithfulness: exact (helper; no source label). -/
theorem gevFamilyConst_mono_time (d : ℕ) {ε : ℝ} (hε : 0 < ε) (Pp : LDParameters d)
    {lam' T C_W S0 Gf0 Gin t t' : ℝ} {B : ℕ → ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hGf0 : 0 ≤ Gf0) (hs : 0 < Pp.s)
    (hlt : lam' < Pp.lam1) (hB : ∀ n, 0 ≤ B n) (htt : |t| ≤ |t'|) :
    gevFamilyConst d hε Pp lam' T C_W S0 Gf0 Gin t B
      ≤ gevFamilyConst d hε Pp lam' T C_W S0 Gf0 Gin t' B := by
  simp only [gevFamilyConst]
  refine Finset.sum_le_sum fun α _ => ?_
  have hgrad : (0 : ℝ) ≤ gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0 :=
    gevGradConst_nonneg hs hlt hGf0 _
  have hrhs : (0 : ℝ) ≤ gevRhsConst d hε lam' Pp.s T C_W S0
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) B α :=
    gevRhsConst_nonneg d hε hT hCW hS0 hgrad hB α
  have hmul := mul_le_mul_of_nonneg_right htt hrhs
  linarith

/-! ## The window radius -/

/-- **The window-uniform Gevrey radius**, the midpoint between the base-time radius `λ(0)` and the
datum's own `λ₁`:

    λ_win = (λ(0) + λ₁)/2 .

Two facts pin the choice, and both are needed: `λ_win < λ₁`, so `Limit.gevBound_gradVCoeff_total`
admits it and the carrier's envelope exists there; and `λ(0) < λ_win`, so every weight radius the
energy layer reads — all of them `lam P t ≤ lam P 0` at `t ≥ 0`
(`LandauDamping.lam_le_lam_zero`) — sits **strictly below** it. That strict **radius** gap is what
replaces the exponent gap `P.s < P.sstar` once the datum's envelope is stated at `P.s`
(`MATH-MAIN-same-exponent`); the earlier choice `Limit.gevUpgradeRadius P (max T 0)` supplies the
first fact but **not** the second, since `(3λ₁ + λ(τ))/4` may fall below `λ(0)`.

Faithfulness: exact (a definition; no source label). -/
def gevWindowRadius (P : LDParameters d) : ℝ := (lam P 0 + P.lam1) / 2

/-- `λ(0) < λ_win`: the strict radius gap the same-exponent workhorse spends. -/
theorem lam_zero_lt_gevWindowRadius (P : LDParameters d) : lam P 0 < gevWindowRadius P := by
  have h := lam_zero_lt_lam1 P
  rw [gevWindowRadius]
  linarith

/-- `λ_win < λ₁`: the admissibility constraint `Limit.gevBound_gradVCoeff_total` imposes. -/
theorem gevWindowRadius_lt_lam1 (P : LDParameters d) : gevWindowRadius P < P.lam1 := by
  have h := lam_zero_lt_lam1 P
  rw [gevWindowRadius]
  linarith

/-- `0 < λ_win`, from `0 < λ(0)`. -/
theorem gevWindowRadius_pos (P : LDParameters d) : 0 < gevWindowRadius P :=
  lt_trans (lam_pos P 0) (lam_zero_lt_gevWindowRadius P)

/-! ## The two window constants -/

/-- **The window-uniform Gevrey constant**: the largest of the horizon-graded constants over the
finitely many covering indices `Finset.range (⌈T⌉₊ + 1)` that `Set.Icc 0 T` can produce, each read
at the window's right endpoint `T` in the time slot.

Faithfulness: exact (a definition; no source label). -/
def gevWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (P : LDParameters d)
    (lam' q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ) (Gf0 Gin T : ℝ) : ℝ :=
  (Finset.range (Nat.ceil T + 1)).sup' (nonempty_range_ceil_succ T)
    (fun n : ℕ => gevFamilyConst d hε P lam' (n : ℝ) C_W
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0) Gf0 Gin T
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ)))

/-- **Every covering index below `⌈T⌉₊` is dominated** — the defining property of
`Limit.gevWindowConst`.

Faithfulness: exact (helper; no source label). -/
theorem le_gevWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (P : LDParameters d)
    (lam' q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ) (Gf0 Gin T : ℝ) {n : ℕ}
    (hn : n ≤ Nat.ceil T) :
    gevFamilyConst d hε P lam' (n : ℝ) C_W
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0) Gf0 Gin T
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ))
      ≤ gevWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 Gin T := by
  rw [gevWindowConst]
  exact Finset.le_sup'
    (f := fun m : ℕ => gevFamilyConst d hε P lam' (m : ℝ) C_W
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (m : ℝ) 0) Gf0 Gin T
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (m : ℝ)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- **The window-uniform Gevrey constant is nonnegative** — the positivity lemma the house style
asks of every named constant. It is `Limit.gevFamilyConst_nonneg` at the index `0`, carried up by
`Limit.le_gevWindowConst`.

Faithfulness: exact (helper; no source label). -/
theorem gevWindowConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (P : LDParameters d)
    {lam' q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} {Gf0 Gin T : ℝ}
    (hCW : 0 ≤ C_W) (hGf0 : 0 ≤ Gf0) (hGin : 0 ≤ Gin) (hs : 0 < P.s) (hlt : lam' < P.lam1) :
    0 ≤ gevWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 Gin T := by
  have hB : ∀ n : ℕ, (0 : ℝ) ≤ barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ) n :=
    fun n => barrierHiConst_nonneg d hε q0 ((0 : ℕ) : ℝ) C_W _ Sf0 Sin n
  have hzero : (0 : ℝ) ≤ gevFamilyConst d hε P lam' ((0 : ℕ) : ℝ) C_W
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ) 0) Gf0 Gin T
      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ)) :=
    gevFamilyConst_nonneg d hε (le_of_eq (Nat.cast_zero (R := ℝ)).symm) hCW (hB 0) hGf0 hGin hs hlt
      hB
  exact le_trans hzero
    (le_gevWindowConst d hε P lam' q0 C_W gamma Nin Sf0 Sin Gf0 Gin T (Nat.zero_le _))

/-- **The window-uniform polynomial budget**: the largest order-`0` barrier value over the finitely
many covering indices `Set.Icc (-T) T` can produce.

Faithfulness: exact (a definition; no source label). -/
def envWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (T : ℝ) : ℝ :=
  (Finset.range (Nat.ceil T + 1)).sup' (nonempty_range_ceil_succ T)
    (fun n : ℕ => barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0)

/-- **Every covering index below `⌈T⌉₊` is dominated** — the defining property of
`Limit.envWindowConst`.

Faithfulness: exact (helper; no source label). -/
theorem le_envWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Nin : ℝ) (Sf0 Sin : ℕ → ℝ)
    (T : ℝ) {n : ℕ} (hn : n ≤ Nat.ceil T) :
    barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) 0
      ≤ envWindowConst d hε q0 C_W gamma Nin Sf0 Sin T := by
  rw [envWindowConst]
  exact Finset.le_sup'
    (f := fun m : ℕ => barrierHi d hε q0 C_W gamma Nin Sf0 Sin (m : ℝ) 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

/-- **The window-uniform polynomial budget is at least `1`** — the positivity lemma, inherited from
the `max 1` clamp `Limit.barrierHi` carries at order `0` (`DEC-P20-graded-order0-clamp`).

Faithfulness: exact (helper; no source label). -/
theorem one_le_envWindowConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Nin : ℝ)
    (Sf0 Sin : ℕ → ℝ) (T : ℝ) : 1 ≤ envWindowConst d hε q0 C_W gamma Nin Sf0 Sin T := by
  have hone : (1 : ℝ) ≤ barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((0 : ℕ) : ℝ) 0 :=
    one_le_barrierHiConst d hε q0 ((0 : ℕ) : ℝ) C_W _ Sf0 Sin 0
  exact le_trans hone
    (le_envWindowConst d hε q0 C_W gamma Nin Sf0 Sin T (Nat.zero_le _))

/-! ## G2 — the window-uniform Gevrey envelope -/

/-- **P23 item G2 — one Gevrey radius and one Gevrey constant for a whole time window.**

The hypothesis `hgrad` is, verbatim, the tenth conclusion of
`Limit.exists_regProfileSolution_globalData13_unconditional` — the **radius-free** graded envelope
that P23 item G1 put there. Everything this theorem does is choose the radius once and dominate the
constant.

**The radius.** `lam' := Limit.gevWindowRadius P = (λ(0) + λ₁)/2`, strictly between `λ(0)` and
`λ₁` by `Limit.lam_zero_lt_lam1`. The upper half is `hgrad`'s admissibility constraint; the lower
half is the **radius gap** every downstream weight (all at `lam P t ≤ lam P 0`) needs against this
envelope now that both carry the exponent `P.s` (`MATH-MAIN-same-exponent`), and it is what the
conclusion states as `lam P 0 < lam'` rather than the weaker `0 < lam'`. Note that `hgrad`'s
constraint `0 ≤ lam' < P.lam1` **does not mention `tau`**, which is exactly why one radius serves
the whole window; before item G1 the radius was pinned to `gevUpgradeRadius P tau` and this theorem
was not provable at all.

**The constant.** `Limit.gevWindowConst`. No monotonicity of `Limit.barrierHi` in the horizon is
used, and none is landed: on `Set.Icc 0 T` the covering index `Limit.glueIndex t = ⌈|t|⌉₊` lies in
the finite `Finset.range (⌈T⌉₊ + 1)`, and the time slot is handled by
`Limit.gevFamilyConst_mono_time` at `|t| ≤ |T|` (`DEC-P22-layerA-gevrey-constant-graded`).

Interval and regime: every real `T`, on `Set.Icc (0 : ℝ) T` (vacuous for `T < 0`); the truncated
range `multiIndexLeDeg d ⌊P.m⌋`; the Gevrey exponent `P.s`.

Faithfulness: exact — window-uniform in both the radius and the constant, with the constants bound
*outside* the window quantifier (`∃ lam' G, … ∀ t ∈ Icc 0 T`, never `∀ t, ∃ G`). -/
theorem gevWindow_of_solution (P : LDParameters d) {ε q0 C_W gamma Nin Gf0 Gin : ℝ}
    {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (_hd : (d : ℝ) < q0) (hCW : 0 < C_W) (_hgam : 1 ≤ gamma)
    {W : LatticeVec d → ℂ}
    (_hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (_D : MomentData d q0 Sf0 Sin f0 f_in)
    (GD : GevData d P Gf0 Gin f0 f_in) (S : RegProfileSolution P ε W)
    (hgrad : ∀ lam' : ℝ, 0 ≤ lam' → lam' < P.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s
          (gevFamilyConst d hε P lam' ((glueIndex tau : ℕ) : ℝ) C_W
            (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
            (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ))) (S.a tau α)) :
    ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α) := by
  intro T
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hlt : gevWindowRadius P < P.lam1 := gevWindowRadius_lt_lam1 P
  have hlampos : (0 : ℝ) < gevWindowRadius P := gevWindowRadius_pos P
  refine ⟨gevWindowRadius P,
    gevWindowConst d hε P (gevWindowRadius P) q0 C_W gamma Nin Sf0 Sin Gf0 Gin T,
    lam_zero_lt_gevWindowRadius P, ?_⟩
  intro t ht α hα
  -- the covering index of a point of the window lies in the finite range `[0, ⌈T⌉₊]`
  have habs : |t| ≤ T := by
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hidx : glueIndex t ≤ Nat.ceil T := Nat.ceil_mono habs
  -- the budget at that horizon is nonnegative, with no hypothesis
  have hB : ∀ n : ℕ,
      (0 : ℝ) ≤ barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) n :=
    fun n => barrierHiConst_nonneg d hε q0 ((glueIndex t : ℕ) : ℝ) C_W _ Sf0 Sin n
  refine (hgrad (gevWindowRadius P) hlampos.le hlt t ht.1 α hα).mono ?_
  calc gevFamilyConst d hε P (gevWindowRadius P) ((glueIndex t : ℕ) : ℝ) C_W
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) 0) Gf0 Gin t
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ))
      ≤ gevFamilyConst d hε P (gevWindowRadius P) ((glueIndex t : ℕ) : ℝ) C_W
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ) 0) Gf0 Gin T
        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex t : ℕ) : ℝ)) :=
        gevFamilyConst_mono_time d hε P (Nat.cast_nonneg _) hCW.le (hB 0) GD.Gf0_nonneg hs0 hlt hB
          (by rw [abs_of_nonneg (le_trans ht.1 ht.2)]; exact habs)
    _ ≤ gevWindowConst d hε P (gevWindowRadius P) q0 C_W gamma Nin Sf0 Sin Gf0 Gin T :=
        le_gevWindowConst d hε P (gevWindowRadius P) q0 C_W gamma Nin Sf0 Sin Gf0 Gin T
          hidx

/-! ## G2′ — the window-uniform polynomial budget -/

/-- **P23 item G2′ — the order-`0` a-priori budget is bounded on every bounded time window.**

`Limit.volterra_hprofile_of_solution_of_envBound`'s `hSloc` slot at order `0`, which no landed
declaration supplies. The same finite-glue-index observation as `Limit.gevWindow_of_solution`, with
no time slot to estimate: `Limit.barrierHi … (glueIndex s) 0` depends on `s` **only** through the
covering index, so a `Finset.sup'` over `Finset.range (⌈T⌉₊ + 1)` is an outright bound. Nothing is
assumed — in particular no monotonicity of `Limit.barrierHi` in the horizon, which is not landed.

Interval and regime: every real `T`, on `{s : |s| ≤ T}` (empty for `T < 0`); order `0` only.

Faithfulness: exact — the constant is bound outside the `s` quantifier. -/
theorem envWindow_of_solution (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Nin : ℝ)
    (Sf0 Sin : ℕ → ℝ) :
    ∀ T : ℝ, ∃ M : ℝ, ∀ s : ℝ, |s| ≤ T →
      barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex s : ℕ) : ℝ) 0 ≤ M := by
  intro T
  refine ⟨envWindowConst d hε q0 C_W gamma Nin Sf0 Sin T, fun s hs => ?_⟩
  have hidx : glueIndex s ≤ Nat.ceil T := Nat.ceil_mono hs
  exact le_envWindowConst d hε q0 C_W gamma Nin Sf0 Sin T hidx

end

end Limit

end LandauDamping
