import LandauDamping.Limit.Existence.Gevrey.ClosureGlobal

/-!
# P20b Tier 3 — branch (F-iii) with **no** Gevrey hypothesis left

Blueprint items T3-8 and T3-9 of `_formalization/p20b_gevrey_exhausting_family.blueprint.md`. This
file is to `Gevrey/ClosureGlobal.lean` what `Gevrey/FieldsGlobalHi.lean` is to
`Gevrey/FieldsGlobal.lean`: the wiring step that runs the estimate chain on the exhausting family
`Limit.exists_family_regProfileHiSolution` constructs, and hands the result to the assembly.

## What changes against `Gevrey/FieldsGlobalHi.lean`

That file discharges **eight** of `Limit.globalData13_solution_fields_glued`'s nine hypotheses and
carries the ninth, `hgradgev`, unproved. Here the ninth is discharged too, by the graded Gevrey
read-off below — so the surviving hypotheses of the headline are exactly the bi-graded a-priori
barrier `hbarrierHi` (`MATH-P20-apriori-barrier`) and the two standing data bundles
`Limit.MomentData` and `Limit.GevData`. Nothing is assumed about the constructed solution.

⚠ **What was proved is not `hgradgev`.** `hgradgev` asks for one constant, uniform in the horizon,
the time and the order, at the **full** radius `Pp.lam1`. That proposition is not attainable from
the landed machinery and it is strictly stronger than branch (F-iii)'s own proof consumes — see
`Limit.globalData13_solution_fields_glued_of_gevBound` (`Gevrey/FieldsGlobal.lean`) for the two
independent reasons. What is proved is the **time-graded envelope at radius
`Limit.gevUpgradeRadius Pp tau`** that the three `GlobalData13` consumers actually read, and the
demonstration that the two are interchangeable at every consumer is that theorem itself: each of
`Limit.S3RegX_gevrey_of_gevBound`, `Limit.integrable_gevrey_of_gevBound` and
`Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` binds its constant implicitly and is invoked at a
single fixed `tau`, so a `tau`-dependent constant composes with all three unchanged.

## The four declarations

* `Limit.gevBound_momentOf_glue_graded_at` — the same read-off at an **arbitrary** admissible radius
  `0 ≤ lam' < Pp.lam1` (P23 item G1). The chain underneath never mentions
  `Limit.gevUpgradeRadius`, so this is a strict generalization with no new proof line, and it is
  what makes a *window-uniform* Gevrey envelope possible at all (see `Limit.gevWindow_of_solution`,
  `Limit/GlobalData/GevWindow.lean`): the landed radius moves with `tau`, so no single `GevBound`
  covers an interval of times until the radius is freed.
* `Limit.gevBound_momentOf_glue_graded` — the graded twin of `Limit.gevBound_momentOf_glue`, at a
  **bi-graded** barrier, now the instance of the above at `lam' := gevUpgradeRadius Pp tau`. See the
  ⚠ below for why the landed one cannot be instantiated.
* `Limit.globalData13_solution_fields_glued_of_family_gev` (T3-8) — the bridge, mirroring
  `Limit.globalData13_solution_fields_glued_of_family` hypothesis for hypothesis with `hgradgev`
  replaced by `Limit.GevData`.
* `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev` (T3-9) — the headline. One
  line: run `Limit.exists_family_regProfileHiSolution` off `hbarrierHi`, then close with the bridge.

## ⚠ The barrier is bi-graded, and what that costs this file

**Regraded 2026-08-28, GATE P20-A branch (A-i) + GATE P20-C branch (C-i), disclosed**
(`DEC-P20-barrier-horizon-uniform`, `DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-gevrey-chain-red-build`). The barrier is `B : ℝ → ℕ → ℝ`, monotone in each slot
(`hBorder`, `hBhorizon`); the datum's budget `Sin : ℕ → ℝ` is a separate object bridged by `hSinB`;
`hbarrierHi`'s quantified `w` carries smooth velocity fibres and interval-integrability of the
graded right-hand side. As in `Gevrey/FieldsGlobalHi.lean`, the one visible consequence for this
file's own conclusions is the order-`0` envelope clause, which now reads
`EnvBound q0 (B (glueIndex t) 0) (glue c t)` in place of a single real `B 0`. No other clause moves.

⚠ **A fourth conjunct arrived 2026-08-29, GATE P20-C branch (C-i′), graded form, and it costs this
file nothing at all.** `hbarrierHi`'s quantified `w` now additionally carries an a-priori graded
envelope on the window, `∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)`,
with `S` existentially bound and absent from the barrier's conclusion — the graded transcription of
the source's standing `f_ε ∈ C([0,T]; X_*)`. It is inherited verbatim from
`Limit.exists_global_regProfileHiSolution_of_barrier` and introduced nowhere here: **this file
applies `hbarrierHi` zero times and forwards it verbatim**, so mirroring the conjunct was a pure
signature edit — no proof line changed and no conclusion moved, unlike the 2026-08-28 regrading
above. One more conjunct on a hypothesis is a strict weakening of that hypothesis, so the headline
is strictly *stronger* than it was (`DEC-P20-barrier-local-boundedness-graded`,
`DEC-P20-gevrey-chain-red-build-2`).

**Two landed declarations cannot be instantiated at the graded barrier, and both are replaced
in-file rather than edited upstream.**

* `Limit.gevBound_momentOf_glue` (and `Limit.gevBound_momentOf_family_uniform` beneath it) binds one
  `B : ℕ → ℝ` and asks for the family's envelope at *that* `B` at **every** horizon `n`. The graded
  family supplies `B (n : ℝ) (∑ β)`, which is a different function at each `n`, so no instantiation
  works. `Limit.gevBound_momentOf_glue_graded` below is the same composition run at the single
  horizon it actually needs — `n := glueIndex tau` — straight off
  `Limit.gevBound_momentOf_of_duhamel`, which already binds its `B` and its
  monotonicity/nonnegativity independently of `Limit.MomentData`. The Gevrey constant is therefore
  read at that horizon's slice of the barrier:
  `Ĝ(τ) = gevFamilyConst d hε Pp (gevUpgradeRadius Pp τ) (glueIndex τ) C_W (B (glueIndex τ) 0) Gf0
  Gin τ (B (glueIndex τ))`, where the landed constant read `(B 0)` and `B`.
* `Limit.globalData13_solution_fields_glued_of_gevBound` binds a single real `B` before the horizon,
  which is exactly the horizon-uniform shape GATE P20-A removed. The bridge therefore assembles the
  seven clauses directly, exactly as `Limit.globalData13_solution_fields_glued_of_family` now does
  (see `Gevrey/FieldsGlobalHi.lean`'s module docstring).

## Why `GevData` is quantified inside the existential

For the same reason `Gevrey/FieldsGlobalHi.lean` gives for `hgradgev`: it is parameterized by `Pp`,
and the family does not depend on `Pp`, so quantifying inside keeps the theorem usable at every
parameter tuple from one invocation. Unlike `hgradgev`, `Limit.GevData` is **not** a statement about
the constructed family — it is a statement about `f0` and `f_in`, both bound outside — so this is a
spelling choice, not a forced shape, and it is not what makes the theorem conditional.

## Inherited conditionality, in full

1. `hbarrierHi`, the bi-graded a-priori barrier. A hypothesis, not a theorem
   (`MATH-P20-apriori-barrier`). Inherited verbatim from
   `Limit.exists_globalData13_solution_fields_glued_of_barrierHi`; this file neither strengthens nor
   weakens it.
2. `Limit.GevData d Pp Gf0 Gin f0 f_in`, the **data**-side Gevrey bundle. Its own disclosed
   narrowing transfers verbatim: the datum's Gevrey envelope is assumed mode-uniform, while
   `Limit.InitialClass.hbddin` supplies it only mode by mode (`Gevrey/Envelope.lean`, item 44). It
   is on exactly the same footing as `Limit.MomentData` and is an input to every landed Part-B
   theorem already.

## Interval and regime

All of `ℝ` for the four solution clauses and for the family's own six; `Set.Ici (0 : ℝ)` for the
three `GlobalData13` clauses, inherited verbatim from
`Limit.globalData13_solution_fields_glued`. Every `d`, every `0 < ε`, every `0 ≤ q0`, every `W` with
`C_W > 0` and `γ ≥ 1`, every datum and equilibrium admitted by
`Limit.MomentData d q0 Sf0 Sin f0 f_in` — whose own budget `Sin` lies inside the barrier at every
nonnegative horizon (`hSinB`) — and `Limit.GevData d Pp Gf0 Gin f0 f_in`; the truncated multi-index
range `multiIndexLeDeg d ⌊Pp.m⌋`; the weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`;
the Gevrey radius `Limit.gevUpgradeRadius Pp τ`, strictly below `Pp.lam1`
(`DEC-P20b-gevrey-gradient-radius`).

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`, for the family and
the glue; `IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`, for the
equation; `IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel`, for the
Duhamel identity the Gevrey envelope is read off;
`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34/H35/H36 of
`thm:P13-main` as transcribed in
`LandauDamping/Gevrey/GlobalClosure/Data.lean`, for the three clauses.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The graded Gevrey read-off at the glued field, at a free radius -/

/-- **P23 item G1 — the graded Gevrey read-off at an ARBITRARY admissible radius.**

`Limit.gevBound_momentOf_glue_graded` below is this theorem at `lam' := gevUpgradeRadius Pp tau`,
and nothing else: the chain it runs on — `Limit.gevBound_momentOf_of_duhamel` and
`Limit.GevBound.mono_radius` — never mentions `Limit.gevUpgradeRadius`, which entered the landed
statement at exactly three places (`hlam0`, `hlt`, and the datum envelope's radius drop). Freeing it
into a bound variable is therefore a strict generalization with no new proof line.

**Why the freedom is worth having.** The landed radius moves with `tau` (it is
`(3 λ₁ + lam Pp tau)/4`), so the landed envelope is at a *different* radius at every time and no
single `GevBound` covers a window. `Limit.gevWindow_of_solution`
(`Limit/GlobalData/GevWindow.lean`) is exactly the step this generalization enables: pick the one
radius `gevUpgradeRadius Pp (max T 0)` once, and read the envelope at that radius at every
`t ∈ [0, T]`.

Interval and regime: every `tau ≥ 0`; every radius `lam'` with `0 ≤ lam' < Pp.lam1`; the truncated
range `multiIndexLeDeg d ⌊Pp.m⌋`. The Gevrey exponent is `Pp.s`, positive by
`LDParameters.hs_lo`/`LDParameters.hs`.

Faithfulness: exact (helper) — `Limit.gevBound_momentOf_glue_graded` with the radius freed; strictly
more general, no hypothesis added. -/
theorem gevBound_momentOf_glue_graded_at {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ} {B : ℝ → ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d Pp Gf0 Gin f0 f_in)
    (hBorder : ∀ σ : ℝ, Monotone (B σ))
    (hSinB : ∀ (σ : ℝ) (n : ℕ), 0 ≤ σ → Sin n ≤ B σ n)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hfenv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (B (n : ℝ) (∑ i, β i)) (momentOf (c n) t β))
    (hfduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (c n) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
    {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {tau : ℝ} (_htau : 0 ≤ tau) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound lam' Pp.s
      (gevFamilyConst d hε Pp lam' ((glueIndex tau : ℕ) : ℝ) C_W
        (B ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau (B ((glueIndex tau : ℕ) : ℝ)))
      (momentOf (glue c) tau α) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hNnn : (0 : ℝ) ≤ ((glueIndex tau : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the barrier's nonnegativity at this horizon, through the datum's own budget
  have hBnn : ∀ j : ℕ, (0 : ℝ) ≤ B ((glueIndex tau : ℕ) : ℝ) j := fun j =>
    le_trans (D.sin_nonneg j) (hSinB _ j hNnn)
  -- the datum's Gevrey envelope, dropped from `λ₁` to the working radius
  have hin : GevBound lam' Pp.s Gin (f_in α) :=
    (GD.hingev α hα).mono_radius hlt.le hs0.le
  have htJ : tau ∈ Set.Icc (-((glueIndex tau : ℕ) : ℝ)) ((glueIndex tau : ℕ) : ℝ) :=
    abs_le.mp (abs_le_glueIndex tau)
  have ht0J : (0 : ℝ) ∈ Set.Icc (-((glueIndex tau : ℕ) : ℝ)) ((glueIndex tau : ℕ) : ℝ) :=
    ⟨neg_nonpos.mpr hNnn, hNnn⟩
  have hJT : ∀ u ∈ Set.Icc (-((glueIndex tau : ℕ) : ℝ)) ((glueIndex tau : ℕ) : ℝ),
      |u| ≤ ((glueIndex tau : ℕ) : ℝ) := fun u hu => abs_le.mpr hu
  have hbase := gevBound_momentOf_of_duhamel (t0 := 0) (T := ((glueIndex tau : ℕ) : ℝ))
    (Gd := Gin) (g_in := f_in) (c := c (glueIndex tau)) (B := B ((glueIndex tau : ℕ) : ℝ))
    hε hq0 hCW hgam hW GD (hBorder _) hBnn hlam0 hlt hJT ht0J Set.ordConnected_Icc
    (hfenv (glueIndex tau)) hα hin htJ (hfduh (glueIndex tau) tau htJ α)
  rw [sub_zero] at hbase
  -- one constant for every truncated order, by domination of a sum of nonnegatives
  rw [momentOf_glue]
  refine hbase.mono ?_
  rw [gevFamilyConst]
  refine Finset.single_le_sum
    (f := fun β : Fin d → ℕ => Gin + |tau| * gevRhsConst d hε lam' Pp.s
      ((glueIndex tau : ℕ) : ℝ) C_W (B ((glueIndex tau : ℕ) : ℝ) 0)
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, β i) Gf0)
      (B ((glueIndex tau : ℕ) : ℝ)) β) (fun β _ => ?_) hα
  have hgrad : (0 : ℝ) ≤ gevGradConst Pp.s Pp.lam1 lam' (∑ i, β i) Gf0 :=
    gevGradConst_nonneg hs0 hlt GD.Gf0_nonneg _
  have hrhs : (0 : ℝ) ≤ gevRhsConst d hε lam' Pp.s
      ((glueIndex tau : ℕ) : ℝ) C_W (B ((glueIndex tau : ℕ) : ℝ) 0)
      (gevGradConst Pp.s Pp.lam1 lam' (∑ i, β i) Gf0)
      (B ((glueIndex tau : ℕ) : ℝ)) β :=
    gevRhsConst_nonneg d hε hNnn hCW.le (hBnn 0) hgrad hBnn β
  have hGin : (0 : ℝ) ≤ Gin := GD.Gin_nonneg
  have := mul_nonneg (abs_nonneg tau) hrhs
  linarith

/-! ## The graded Gevrey read-off at the glued field -/

/-- **T3-6 at a bi-graded barrier — the glued global field's velocity moments carry a Gevrey
envelope at every `tau ≥ 0`, at the radius the three `GlobalData13` consumers use.**

The graded twin of `Limit.gevBound_momentOf_glue`, which binds one `B : ℕ → ℝ` and asks for the
family's envelope at that same `B` at **every** horizon. Under GATE P20-A branch (A-i) the family
supplies `B (n : ℝ) (∑ β)` — a different order-graded function at each `n` — so the landed statement
has no instantiation here, and this is it run at the single horizon it needs
(`DEC-P20-barrier-horizon-uniform`).

`Limit.momentOf_glue` is a *definitional* equality — `Limit.glue c tau = c (glueIndex tau) tau` and
`Limit.momentOf` reads its field at one time only — so this needs no coherence hypothesis and no
uniqueness theory: rewrite, then run `Limit.gevBound_momentOf_of_duhamel` at
`J := Set.Icc (-(N:ℝ)) N`, `t0 := 0`, `T := (N:ℝ)`, `N := glueIndex tau` and the barrier's slice
`B (N : ℝ)`, then uniformize over the truncated order range by `Finset.single_le_sum` exactly as
`Limit.gevBound_momentOf_family_uniform` does. The barrier's monotonicity in the order is `hBorder`
at that horizon, and its nonnegativity comes from the datum's budget through `hSinB` — neither is
read off `Limit.MomentData`'s budget slot any more, which is the whole content of the `Sin`/`B`
decoupling.

The constant is `Limit.gevFamilyConst … tau …` at the covering horizon's slice of the barrier: a
function of `tau` through the explicit time slot, through the horizon `glueIndex tau`, and now also
through `B (glueIndex tau)`. It is **not** uniform in `tau`, and it should not be: this is a
propagation statement, and each consumer binds its constant implicitly and is invoked at a single
fixed `tau`.

Interval and regime: every `tau ≥ 0`; the truncated range `multiIndexLeDeg d ⌊Pp.m⌋`; radius
`Limit.gevUpgradeRadius Pp tau`, strictly below `Pp.lam1`.

Faithfulness: exact (helper) — the same proposition as `Limit.gevBound_momentOf_glue`, at a
bi-graded barrier. -/
theorem gevBound_momentOf_glue_graded {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ} {B : ℝ → ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d Pp Gf0 Gin f0 f_in)
    (hBorder : ∀ σ : ℝ, Monotone (B σ))
    (hSinB : ∀ (σ : ℝ) (n : ℕ), 0 ≤ σ → Sin n ≤ B σ n)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hfenv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (B (n : ℝ) (∑ i, β i)) (momentOf (c n) t β))
    (hfduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (c n) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
    {tau : ℝ} (htau : 0 ≤ tau) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound (gevUpgradeRadius Pp tau) Pp.s
      (gevFamilyConst d hε Pp (gevUpgradeRadius Pp tau) ((glueIndex tau : ℕ) : ℝ) C_W
        (B ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau (B ((glueIndex tau : ℕ) : ℝ)))
      (momentOf (glue c) tau α) :=
  gevBound_momentOf_glue_graded_at hε hq0 hCW hgam hW D GD hBorder hSinB hfenv hfduh
    (gevUpgradeRadius_nonneg Pp tau) (gevUpgradeRadius_lt_lam1 htau) htau hα

/-! ## T3-8 — the bridge, with the Gevrey hypothesis discharged -/

/-- **T3-8 — branch (F-iii) at a graded exhausting family, with no Gevrey hypothesis on the
solution.**

The hypotheses `hfzero`–`hfeqn` are, verbatim and in order, the six conjuncts of
`Limit.exists_family_regProfileHiSolution`'s conclusion, exactly as in
`Limit.globalData13_solution_fields_glued_of_family`. The difference is the whole content of Tier 3:
where that theorem takes `hgradgev` — an unproved Gevrey envelope on the constructed family — this
one takes the **data** bundle `Limit.GevData d Pp Gf0 Gin f0 f_in` and derives the Gevrey clause
from it through `Limit.gevBound_momentOf_glue_graded`, at the constant

    Ĝ(τ) = gevFamilyConst d hε Pp (gevUpgradeRadius Pp τ) (glueIndex τ) C_W (B (glueIndex τ) 0)
             Gf0 Gin τ (B (glueIndex τ)) .

That constant grows affinely in `|τ|` and, through the covering horizon `glueIndex τ`, in the
absolute horizon — now in two ways, since the barrier's own slice moves with that horizon too. It is
not uniform in `τ` and it should not be: this is a regularity-**propagation** statement, not a decay
statement, and each of the three consumers binds its constant implicitly and is invoked at one
fixed `τ`.

Strictly stronger than `Limit.globalData13_solution_fields_glued_of_family`, which it otherwise
mirrors: same conclusion, with the Gevrey hypothesis on the solution replaced by a bundle about the
equilibrium and the datum. All three barrier hypotheses are used here — `hBhorizon` at order `0` for
order-`0` coherence, `hBorder` and `hSinB` for the Gevrey read-off's monotonicity and nonnegativity.

⚠ **A fourth conclusion arrived 2026-08-30 (P23 item G1), and it is a strengthening**: the
**radius-free** graded envelope, `∀ lam', 0 ≤ lam' → lam' < Pp.lam1 → …`, read off
`Limit.gevBound_momentOf_glue_graded_at`. No hypothesis moves and the three landed conclusions are
character for character what they were. It is carried rather than left to the caller because the
caller (`Limit.gevWindow_of_solution`) needs it at a radius chosen *after* the horizon is known, and
recovering it downstream would mean re-running the whole estimate chain.

Interval and regime: all of `ℝ` for the four solution clauses, `Set.Ici (0 : ℝ)` for the three
`GlobalData13` clauses; the truncated range `multiIndexLeDeg d ⌊Pp.m⌋`; radius
`Limit.gevUpgradeRadius Pp τ`.

faithfulness: as `Limit.globalData13_solution_fields_glued_of_gevBound`, minus the Gevrey
hypothesis and with the order-`0` envelope clause graded through the covering horizon (GATE P20-A
branch (A-i)) — i.e. strictly stronger than `Limit.globalData13_solution_fields_glued_of_family`,
which it otherwise mirrors. -/
theorem globalData13_solution_fields_glued_of_family_gev {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ}
    {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    {Pp : LDParameters d} {Gf0 Gin : ℝ} (GD : GevData d Pp Gf0 Gin f0 f_in)
    (hBorder : ∀ σ : ℝ, Monotone (B σ))
    (hBhorizon : ∀ n : ℕ, Monotone (fun σ : ℝ => B σ n))
    (hSinB : ∀ (σ : ℝ) (n : ℕ), 0 ≤ σ → Sin n ≤ B σ n)
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hfzero : ∀ (n : ℕ) (β : Fin d → ℕ), momentOf (c n) 0 β = f_in β)
    (hfenv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (B (n : ℝ) (∑ i, β i)) (momentOf (c n) t β))
    (hfsm : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => c n t k (xToEuclidean ζ)))
    (hfint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhs ε W f0 s (momentOf (c n) s) β k η) volume 0 t)
    (hfduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (c n) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
    (hfeqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => momentOf (c n) s β k η)
        (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t) :
    (glue c 0 = f_in 0
        ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ) 0) (glue c t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (glue c t k))
        ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => glue c s k η)
              (regProfileRhsZero ε W f0 t (glue c t) k η) t)
      ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
          S3RegX (Nat.floor Pp.m) (fun ζ : X d =>
            ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * momentOf (glue c) tau 0 k (xToEuclidean ζ)))
      ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
          ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
            Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
                * ‖momentOf (glue c) tau α k ξ‖) ^ 2) volume)
      ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
          weightedCoeffSq (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s)
            (mixedCoeffUncurry (momentOf (glue c) tau α)) ≠ ⊤)
      ∧ (∀ lam' : ℝ, 0 ≤ lam' → lam' < Pp.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
          ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
            GevBound lam' Pp.s
              (gevFamilyConst d hε Pp lam' ((glueIndex tau : ℕ) : ℝ) C_W
                (B ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau (B ((glueIndex tau : ℕ) : ℝ)))
              (momentOf (glue c) tau α)) := by
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := MomentData.sum_zero_multiIndex d
  -- the graded barrier at order `0` IS the order-`0` barrier: no bridging lemma
  have hbar0 : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ) 0) (c n t) := by
    intro n t ht
    have h := hfenv n t ht 0
    rwa [hsum0, momentOf_zero] at h
  have hzero : ∀ n : ℕ, c n 0 = f_in 0 := by
    intro n
    have h := hfzero n 0
    rwa [momentOf_zero] at h
  have hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k) := fun n t ht k => continuous_of_contDiff_chart (hfsm n t ht k)
  -- the graded vector field at `β = 0` is the order-`0` one (`Limit.regProfileRhs_zero_eq`)
  have hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t := by
    intro n t ht k η
    simpa only [regProfileRhs_zero_eq, momentOf_zero] using hfint n t ht 0 k η
  have hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = f_in 0 k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η := by
    intro n t ht k η
    simpa only [regProfileRhs_zero_eq, momentOf_zero] using hfduh n t ht 0 k η
  have heqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun s => c n s k η) (regProfileRhsZero ε W f0 t (c n t) k η) t := by
    intro n t ht k η
    simpa only [regProfileRhs_zero_eq, momentOf_zero] using hfeqn n t ht 0 k η
  have hB0nn : ∀ i : ℕ, (0 : ℝ) ≤ B (i : ℝ) 0 := fun i =>
    (hbar0 i 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg i), Nat.cast_nonneg i⟩).nonneg
  -- the family's zeroth-moment envelope moves with the horizon, so order-`0` coherence is the
  -- GRADED lemma at `fun σ => B σ 0`, fed by the step family uniform in the datum radius
  have hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η :=
    fun m n t htm htn k η =>
      glue_coherent_of_unique_graded (B := fun σ : ℝ => B σ 0) (hBhorizon 0)
        (fun i T => exists_stepFamily_all_radii hε hq0 hCW hgam W hW D.hf0envZero
          (D.sf0_nonneg 0) D.hf0cont (B (i : ℝ) 0) T (hB0nn i))
        hbar0 hcont hint hduh m n t htm htn k η
  have hsol := glue_solves (Sn := fun n : ℕ => B (n : ℝ) 0) hcoh hzero hbar0 hcont heqn
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (-(glueIndex t : ℝ)) (glueIndex t : ℝ) :=
    fun t => abs_le.mp (abs_le_glueIndex t)
  have hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)) := by
    intro t k
    simpa only [glue_apply] using hfsm (glueIndex t) t (hmem t) k
  -- the ninth hypothesis, no longer hypothesized: T3-6 at the glued field, bi-graded
  have hgev : ∀ tau : ℝ, 0 ≤ tau → ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
      GevBound (gevUpgradeRadius Pp tau) Pp.s
        (gevFamilyConst d hε Pp (gevUpgradeRadius Pp tau) ((glueIndex tau : ℕ) : ℝ) C_W
          (B ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau (B ((glueIndex tau : ℕ) : ℝ)))
        (momentOf (glue c) tau α) :=
    fun tau htau α hα =>
      gevBound_momentOf_glue_graded hε hq0 hCW hgam hW D GD hBorder hSinB hfenv hfduh htau hα
  -- the radius-free companion (P23 item G1), which the window-uniform envelope consumes
  have hat : ∀ lam' : ℝ, 0 ≤ lam' → lam' < Pp.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
        GevBound lam' Pp.s
          (gevFamilyConst d hε Pp lam' ((glueIndex tau : ℕ) : ℝ) C_W
            (B ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau (B ((glueIndex tau : ℕ) : ℝ)))
          (momentOf (glue c) tau α) :=
    fun lam' hlam0 hlt tau htau α hα =>
      gevBound_momentOf_glue_graded_at hε hq0 hCW hgam hW D GD hBorder hSinB hfenv hfduh
        hlam0 hlt htau hα
  exact ⟨hsol,
    fun tau htau k => S3RegX_gevrey_of_gevBound htau k (hsm tau k) (hgev tau htau),
    fun tau htau k α hα => integrable_gevrey_of_gevBound htau k (hsm tau k) (hgev tau htau α hα),
    fun tau htau α hα => weightedCoeffSq_gevrey_of_gevBound_ne_top htau (hgev tau htau α hα),
    hat⟩

/-! ## T3-9 — the headline: the graded barrier and the standing data, and nothing else -/

/-- **T3-9 — GATE P20b-F branch (F-iii), unconditional except for the bi-graded a-priori barrier and
the standing data bundles.**

Run `Limit.exists_family_regProfileHiSolution` off `hbarrierHi`, then close with T3-8. The
conclusion exhibits the exhausting family together with the six facts that make it a genuine graded
Duhamel-from-`0` solution family — so the implication that follows cannot be satisfied vacuously by
a junk `c` — and then asserts branch (F-iii)'s three `GlobalData13` clauses at the glued field, at
**every** `Pp` for which the equilibrium and the datum carry `Limit.GevData`'s Gevrey envelopes.

⚠ **What changed against `Limit.exists_globalData13_solution_fields_glued_of_barrierHi`.** That
theorem's last conjunct is `∀ Pp Ĝ, hgradgev(Pp, Ĝ) → (three clauses)`: an unproved assumption about
the constructed solution. This one's is `∀ Pp Gf0 Gin, GevData d Pp Gf0 Gin f0 f_in → (three
clauses)`: the standing data bundle Part B assumes everywhere, about `f0` and `f_in` alone. That
move is the whole content of Tier 3.

⚠ **Regraded 2026-08-28 (GATE P20-A branch (A-i), GATE P20-C branch (C-i)), disclosed.** The barrier
is bi-graded `B : ℝ → ℕ → ℝ` with `hBorder`/`hBhorizon`, the datum carries its own budget `Sin`
bridged to the barrier by `hSinB`, `hbarrierHi`'s quantified `w` carries smooth velocity fibres and
an interval-integrable graded right-hand side, and the glued order-`0` envelope reads
`B (glueIndex t) 0` where it read a single real `B 0`. All four changes are inherited verbatim from
`Limit.exists_global_regProfileHiSolution_of_barrier`; none is introduced here
(`DEC-P20-barrier-horizon-uniform`, `DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-gevrey-chain-red-build`).

⚠ **Restated 2026-08-29 (GATE P20-C branch (C-i′), graded form), disclosed.** `hbarrierHi`'s
quantified `w` now also carries an a-priori graded envelope on the window,
`∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)`, with `S` absent from the
barrier's conclusion. Inherited verbatim from
`Limit.exists_global_regProfileHiSolution_of_barrier` like the other four, and mirrored here by a
signature edit alone — `hbarrierHi` is forwarded, never applied, so the proof is character for
character what it was and **nothing in this conclusion moved**. A further conjunct on a hypothesis
weakens that hypothesis, so this theorem is strictly stronger
(`DEC-P20-barrier-local-boundedness-graded`, `DEC-P20-gevrey-chain-red-build-2`).

⚠ **A fourth clause arrived 2026-08-30 (P23 item G1), inside the implication and forwarded
verbatim from the bridge**: the radius-free graded Gevrey envelope, at every `lam'` with
`0 ≤ lam' < Pp.lam1`. It is a strengthening — no hypothesis moves, and the three landed
`GlobalData13` clauses are unchanged.

⚠ **Still conditional, in exactly two inherited ways, and neither is introduced here.**
`hbarrierHi`, the bi-graded a-priori barrier, is a hypothesis rather than a theorem
(`MATH-P20-apriori-barrier`), inherited verbatim from Tier 2 and from order-`0` Part C before it.
And `Limit.GevData`'s datum half is assumed **mode-uniform**, while `Limit.InitialClass.hbddin`
supplies it only mode by mode (`Gevrey/Envelope.lean`, item 44). Nothing else is assumed: in
particular nothing about the constructed solution's Gevrey regularity, which is what Tier 3 proves.

Interval and regime: all of `ℝ` for the family's six conjuncts and for the four solution clauses;
`Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses; the truncated range
`multiIndexLeDeg d ⌊Pp.m⌋`; the weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`.

faithfulness: weaker: the bi-graded a-priori barrier `hbarrierHi` (`MATH-P20-apriori-barrier`,
graded restatement) is a hypothesis rather than a theorem, and the three `GlobalData13` clauses hold
at every `Pp` for which the equilibrium and datum carry `Limit.GevData`'s mode-uniform Gevrey
envelopes, whose datum half `Limit.InitialClass.hbddin` supplies only mode by mode. -/
theorem exists_globalData13_solution_fields_glued_of_barrierHi_gev {ε q0 C_W gamma : ℝ}
    {Sf0 Sin : ℕ → ℝ} {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hBorder : ∀ σ : ℝ, Monotone (B σ))
    (hBhorizon : ∀ n : ℕ, Monotone (fun σ : ℝ => B σ n))
    (hSinB : ∀ (σ : ℝ) (n : ℕ), 0 ≤ σ → Sin n ≤ B σ n)
    (hbarrierHi : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun ζ : X d => w t k (xToEuclidean ζ))) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s => regProfileRhs ε W f0 s (momentOf w s) β k η) volume 0 t) →
      (∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (S (∑ i, β i)) (momentOf w t β)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        momentOf w t β k η
          = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η) →
      ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (B σ (∑ i, β i)) (momentOf w t β)) :
    ∃ c : ℕ → ℝ → MixedCoeffField d d,
      (∀ (n : ℕ) (β : Fin d → ℕ), momentOf (c n) 0 β = f_in β)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
            EnvBound q0 (B (n : ℝ) (∑ i, β i)) (momentOf (c n) t β))
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
            ContDiff ℝ ∞ (fun ζ : X d => c n t k (xToEuclidean ζ)))
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            IntervalIntegrable
              (fun s => regProfileRhs ε W f0 s (momentOf (c n) s) β k η) volume 0 t)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            momentOf (c n) t β k η
              = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (c n) s) β k η)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf (c n) s β k η)
              (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t)
        ∧ ∀ (Pp : LDParameters d) (Gf0 Gin : ℝ), GevData d Pp Gf0 Gin f0 f_in →
            (glue c 0 = f_in 0
                ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ) 0) (glue c t))
                ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (glue c t k))
                ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                    HasDerivAt (fun s => glue c s k η)
                      (regProfileRhsZero ε W f0 t (glue c t) k η) t)
              ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
                  S3RegX (Nat.floor Pp.m) (fun ζ : X d =>
                    ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k
                        (xToEuclidean ζ) : ℝ) : ℂ)
                      * momentOf (glue c) tau 0 k (xToEuclidean ζ)))
              ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
                  ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
                    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
                      (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
                        * ‖momentOf (glue c) tau α k ξ‖) ^ 2) volume)
              ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
                  weightedCoeffSq (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s)
                    (mixedCoeffUncurry (momentOf (glue c) tau α)) ≠ ⊤)
              ∧ (∀ lam' : ℝ, 0 ≤ lam' → lam' < Pp.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
                  ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
                    GevBound lam' Pp.s
                      (gevFamilyConst d hε Pp lam' ((glueIndex tau : ℕ) : ℝ) C_W
                        (B ((glueIndex tau : ℕ) : ℝ) 0) Gf0 Gin tau
                        (B ((glueIndex tau : ℕ) : ℝ)))
                      (momentOf (glue c) tau α)) := by
  obtain ⟨c, hfzero, hfenv, hfsm, hfint, hfduh, hfeqn⟩ :=
    exists_family_regProfileHiSolution hε hq0 hCW hgam W hW D hBorder hBhorizon hSinB hbarrierHi
  exact ⟨c, hfzero, hfenv, hfsm, hfint, hfduh, hfeqn, fun _Pp _Gf0 _Gin GD =>
    globalData13_solution_fields_glued_of_family_gev hε hq0 hCW hgam W hW D GD hBorder hBhorizon
      hSinB hfzero hfenv hfsm hfint hfduh hfeqn⟩

end

end Limit

end LandauDamping
