import LandauDamping.Limit.Existence.Gevrey.FieldsGlobal
import LandauDamping.Limit.Existence.ContinuationHi

/-!
# P20b Layer G4d — branch (F-iii) with its exhausting family supplied by construction

`Gevrey/FieldsGlobal.lean` states GATE P20b-F branch (F-iii),
`Limit.globalData13_solution_fields_glued`, against a **hypothesized** exhausting family: nine
hypotheses, seven of them the order-`0` bundle of `Limit.exists_global_regProfileRhsZeroSolution`
(`hstep`, `hbarrier`, `hzero`, `hcont`, `hint`, `hduh`, `heqn`) and two graded (`hgradsm`,
`hgradgev`). `Limit/Existence/ContinuationHi.lean` **constructs** a graded exhausting family
(`Limit.exists_family_regProfileHiSolution`) from the graded a-priori barrier alone.

This module composes the two. Of the nine hypotheses, **eight** are discharged by the construction
and one — `hgradgev`, the Gevrey envelope on the family's velocity moments — survives, because
nothing landed produces it (`MATH-P20-gevrey-upgrade`, and the graded-family blueprint deferred at
its GATE 3).

## The three declarations, and why there are three

* `momentOf_glue_solves_of_family` is the graded solution half, factored out: it discharges
  `Limit.momentOf_glue_solves`'s coherence hypothesis from the family's own six conjuncts and hands
  back the glued datum, the bi-graded envelope, the smooth fibres and the **graded** equation. It is
  a declaration rather than a `have` because the graded equation has a second consumer on a
  different import path — `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_
  unconditional` (`Barrier/UnconditionalHi.lean`), whose bridge is
  `Limit.globalData13_solution_fields_glued_of_family_gev` in `Gevrey/ClosureGlobalHi.lean` and so
  does **not** route through this file's headline.
* `globalData13_solution_fields_glued_of_family` is the bridge: it takes the six conjuncts of
  `Limit.exists_family_regProfileHiSolution`'s conclusion as flat hypotheses about a given family
  `c`, plus `hgradgev` and the standing data `Limit.MomentData`, and delivers branch (F-iii)'s
  conclusion at `Limit.glue c`. Nothing in it is existential, so it is the reusable half.
* `exists_globalData13_solution_fields_glued_of_barrierHi` is the headline: it runs the graded
  continuation, so its own hypotheses are exactly those of
  `Limit.exists_global_regProfileHiSolution_of_barrier` — `hε`, `hq0`, `hCW`, `hgam`, `hW`, `D`,
  `hBorder`, `hBhorizon`, `hSinB`, `hbarrierHi` — and the Gevrey hypothesis moves inside the
  existential, where it belongs: it is a statement *about the constructed family*, which does not
  exist until the construction has run.

⚠ **The shape of the headline is forced, and it is not a weakening.** `hgradgev` mentions the family
`c`, and `c` is produced by the construction, so it cannot be a binder of the theorem. The
conclusion therefore exhibits `c`, states the six facts that make it a genuine graded
Duhamel-from-`0` solution family (so the implication that follows is not vacuously satisfiable by a
junk `c`), and then asserts the implication `hgradgev c → (F-iii)'s conclusion` at every `Pp` and
`Ĝ` — the family depends on neither, which is why they are quantified *inside*.

## ⚠ The barrier is bi-graded, and the glued envelope moves with the horizon

**Regraded 2026-08-28, GATE P20-A branch (A-i) + GATE P20-C branch (C-i), disclosed.** This file is
the Gevrey-layer consumer of the repair landed in `Limit/Existence/{ExtendHi,ContinuationHi}.lean`,
and it inherits all three of that repair's moving parts
(`DEC-P20-barrier-horizon-uniform`, `DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-gevrey-chain-red-build`):

* `B : ℝ → ℕ → ℝ`, read at the horizon **and** at the total velocity-moment order, monotone in each
  slot (`hBorder`, `hBhorizon`). The landed shape graded by the order alone — one envelope ball
  serving every finite window at once — is strictly stronger than `prop:P00-continuation`, whose
  constant grows with the horizon.
* the datum's budget `Sin : ℕ → ℝ` is a **separate object** from the barrier, bridged by `hSinB`;
  the landed call sites passed the barrier itself into `Limit.MomentData`'s budget slot.
* `hbarrierHi`'s quantified `w` carries smooth velocity fibres and interval-integrability of the
  graded right-hand side, ahead of the Duhamel identity.

⚠ **A fourth conjunct arrived 2026-08-29, GATE P20-C branch (C-i′), graded form.** `hbarrierHi`'s
quantified `w` now additionally carries an a-priori graded envelope on the window,
`∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)`, with `S` existentially
bound and absent from the barrier's conclusion — the graded transcription of the source's standing
`f_ε ∈ C([0,T]; X_*)`. Like the other three it is inherited verbatim from
`Limit.exists_global_regProfileHiSolution_of_barrier` and introduced nowhere here: **this file
applies `hbarrierHi` zero times and forwards it verbatim**, so mirroring the conjunct was a pure
signature edit — no proof line changed and no conclusion moved. One more conjunct on a hypothesis is
a strict weakening of that hypothesis, so the headline is strictly *stronger* than it was
(`DEC-P20-barrier-local-boundedness-graded`, `DEC-P20-gevrey-chain-red-build-2`).

**The consequence for this file's own conclusions, stated plainly.** Where the landed statements
read `EnvBound q0 (B 0) (glue c t)` — one order-`0` envelope for all time — both now read
`EnvBound q0 (B (glueIndex t) 0) (glue c t)`: the barrier at the least integer horizon covering `t`,
at order `0`. That is a genuine change to what the theorems conclude and it is the *point* of the
gate, not a casualty of it; the horizon-uniform form asserted a global-in-time invariant ball that
the source does not claim. Every other clause — the datum at `t = 0`, fibre continuity, the
equation at `α = 0` at every real time, and the three `GlobalData13` clauses — is unchanged, because
none of them mentions the envelope constant.

## Why the order-`0` bundle is a specialization, not a bridge

Every one of the seven order-`0` hypotheses is the graded family's own statement read at `β = 0`:

* the graded barrier at order `0` — `B (n : ℝ) (∑ i, (0 : Fin d → ℕ) i) = B (n : ℝ) 0`
  (`Limit.MomentData.sum_zero_multiIndex`) and `Limit.momentOf_zero`. **The graded barrier
  `hbarrierHi` and the order-`0` barrier need no bridging lemma**: the graded one is indexed by the
  *order*, and its value at order `0` is literally the order-`0` constant.
* `hzero`, `hcont`, `hint`, `hduh`, `heqn` likewise, through `Limit.momentOf_zero` and
  `Limit.regProfileRhs_zero_eq` (the graded vector field at `β = 0` is the order-`0` one).
* local existence is the *only* one not read off the family, and under the graded barrier it is the
  **all-radii** step family `Limit.exists_stepFamily_all_radii` rather than the fixed-radius
  `Limit.exists_stepFamily`, because the datum radius at horizon `n` is now `B n 0` and the
  coherence argument compares two horizons.

`hgradsm` is, character for character, the third conjunct of
`Limit.exists_family_regProfileHiSolution`.

⚠ **The bridge no longer routes through `Limit.globalData13_solution_fields_glued`.** That theorem
binds a *single real* `B` before the horizon (`hbarrier : ∀ n, ∀ t ∈ [−n, n], EnvBound q0 B (c n t)`
and `∀ t, EnvBound q0 B (glue c t)`), which is exactly the horizon-uniform shape GATE P20-A removed;
no instantiation of it can carry a horizon-graded envelope. The bridge therefore assembles the same
seven clauses directly from the pieces that are already horizon-graded — `Limit.glue_solves` at
`Sn := fun n => B n 0`, `Limit.glue_coherent_of_unique_graded` fed by
`Limit.exists_stepFamily_all_radii`, and `Limit.S3RegX_gevrey_of_gevBound`,
`Limit.integrable_gevrey_of_gevBound`, `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` for the
three `GlobalData13` clauses, which never see the envelope at all. It is the same composition
`Limit.globalData13_solution_fields_glued_of_gevBound` performs, at the graded constant.

## Interval and regime

All of `ℝ` for the four solution clauses; `Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses,
inherited verbatim from `Limit.globalData13_solution_fields_glued`. Every `d`, every `0 < ε`, every
`0 ≤ q0`, every `W` with `C_W > 0` and `γ ≥ 1`, every datum and equilibrium admitted by
`Limit.MomentData d q0 Sf0 Sin f0 f_in`, whose own budget `Sin` lies inside the barrier at every
nonnegative horizon (`hSinB`); the truncated multi-index range `multiIndexLeDeg d ⌊Pp.m⌋`; the
weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`, for the family and
the glue; `IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`, for the
equation; `IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34/H35/H36 of
`thm:P13-main` as transcribed in `LandauDamping/Gevrey/GlobalClosure/Data.lean`, for the three
clauses.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The graded solution half, packaged once -/

/-- **The glued field solves `eq:reg-profile` at EVERY velocity-moment order, straight off the
family's six conjuncts.**

`Limit.momentOf_glue_solves` needs order-`0` coherence of the family, and coherence is where the
local theory enters: under the horizon-graded barrier the datum radius at horizon `n` is `B n 0`,
which *moves with `n`*, so it is the all-radii step family `Limit.exists_stepFamily_all_radii` and
`Limit.glue_coherent_of_unique_graded` that apply here rather than their fixed-radius twins. This
lemma performs that derivation once and hands back all four graded conclusions — the datum at
`t = 0` at every order, the bi-graded envelope at the covering horizon, smooth velocity fibres, and
the **graded** equation as a genuine two-sided `HasDerivAt` at every real time.

It exists because the graded equation has two consumers on different import paths:
`Limit.globalData13_solution_fields_glued_of_family` below, and
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional`
(`Barrier/UnconditionalHi.lean`), whose own bridge is
`Limit.globalData13_solution_fields_glued_of_family_gev` in `Gevrey/ClosureGlobalHi.lean` and
therefore does **not** route through this file's headline. Factoring the derivation here is what
keeps the second consumer a one-liner instead of a copy of this proof.

⚠ **Neither `hBorder` nor `hSinB` is needed.** Only order `0` is ever compared, and the order-`0`
barrier's nonnegativity is read off the family's own envelope (`Limit.EnvBound.nonneg`) rather than
off the datum's budget.

Interval and regime: all of `ℝ`, every multi-index, no truncation; every `d`, every `0 < ε`, every
`0 ≤ q0`, every `W` with `C_W > 0` and `γ ≥ 1`, every datum admitted by
`Limit.MomentData d q0 Sf0 Sin f0 f_in`.

Faithfulness: exact (helper) — `Limit.momentOf_glue_solves` with its coherence hypothesis
discharged from the same inputs `Limit.exists_family_regProfileHiSolution` already delivers. -/
theorem momentOf_glue_solves_of_family {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ}
    {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hBhorizon : ∀ n : ℕ, Monotone (fun σ : ℝ => B σ n))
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
    (∀ β : Fin d → ℕ, momentOf (glue c) 0 β = f_in β)
      ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
          EnvBound q0 (B (glueIndex t : ℝ) (∑ i, β i)) (momentOf (glue c) t β))
      ∧ (∀ (t : ℝ) (k : LatticeVec d),
          ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)))
      ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          HasDerivAt (fun s => momentOf (glue c) s β k η)
            (regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t := by
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := MomentData.sum_zero_multiIndex d
  -- the graded barrier at order `0` IS the order-`0` barrier: no bridging lemma
  have hbar0 : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ) 0) (c n t) := by
    intro n t ht
    have h := hfenv n t ht 0
    rwa [hsum0, momentOf_zero] at h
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
  -- the order-`0` barrier is nonnegative at every horizon, read off the family itself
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
  exact momentOf_glue_solves hcoh hfzero hfenv hfsm hfeqn

/-! ## The bridge — branch (F-iii) at a given graded exhausting family -/

/-- **Branch (F-iii) at a graded exhausting family, with only the Gevrey envelope assumed.**

The hypotheses `hfzero`–`hfeqn` are, verbatim and in order, the six conjuncts of
`Limit.exists_family_regProfileHiSolution`'s conclusion; `hgradgev` is
`Limit.globalData13_solution_fields_glued`'s second graded hypothesis, unchanged. The conclusion is
that theorem's conclusion, at `c_in := f_in 0` and — after the 2026-08-28 regrading — at the
**horizon-graded** order-`0` envelope `B (glueIndex t) 0` in place of a single real `B 0`.

⚠ **`hBhorizon` is used at order `0` only**, to raise member `i`'s envelope to member `j`'s inside
`Limit.glue_coherent_of_unique_graded`; the full bi-graded monotonicity is taken because that is the
vocabulary of the chain this file consumes, and the headline carries it anyway. Neither `hBorder`
nor `hSinB` is needed here: the order-`0` barrier's nonnegativity is read off the family's own
envelope (`Limit.EnvBound.nonneg`).

⚠ **This does not call `Limit.globalData13_solution_fields_glued`** — that theorem's envelope is
horizon-uniform by construction. See the module docstring.

⚠ **Two conjuncts added 2026-08-29 (P22 item A1), and both are strengthenings.** The glued block
gains a fifth clause — the **graded** equation `HasDerivAt (fun s => momentOf (glue c) s β k η)
(regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t` at every real `t` and every multi-index `β`,
read off `Limit.momentOf_glue_solves` through `Limit.momentOf_glue_solves_of_family` — and the
conclusion gains a final clause, the pointwise Gevrey envelope `hgev` at radius
`Limit.gevUpgradeRadius Pp tau`, which this proof already computed and then discarded into its three
`GlobalData13` consumers. Neither adds a hypothesis and neither moves an existing clause: a conjunct
added to a conclusion is a strengthening. They exist because `Limit.RegProfileSolution`'s `heqn`
field is the graded equation on the *truncated* multi-index range at `t ≥ 0`, and Layers C and D of
P22 consume the Gevrey envelope directly.

Faithfulness: as `Limit.globalData13_solution_fields_glued`, with the order-`0` envelope clause
graded through the covering horizon (GATE P20-A branch (A-i)), and strengthened by the graded
equation and the Gevrey envelope. -/
theorem globalData13_solution_fields_glued_of_family {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ}
    {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hBhorizon : ∀ n : ℕ, Monotone (fun σ : ℝ => B σ n))
    {c : ℕ → ℝ → MixedCoeffField d d} {Pp : LDParameters d} {Ghat : ℝ}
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
        (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t)
    (hgradgev : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
        GevBound Pp.lam1 Pp.s Ghat (momentOf (c n) t α)) :
    (glue c 0 = f_in 0
        ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ) 0) (glue c t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (glue c t k))
        ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => glue c s k η)
              (regProfileRhsZero ε W f0 t (glue c t) k η) t)
        ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf (glue c) s β k η)
              (regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t)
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
      ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
          GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat (momentOf (glue c) tau α)) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := MomentData.sum_zero_multiIndex d
  -- the graded solution half — coherence, the glued datum, the bi-graded envelope, the smooth
  -- fibres and the GRADED equation — in one call
  obtain ⟨hHzero, hHenv, hHsm, hHeqn⟩ :=
    momentOf_glue_solves_of_family hε hq0 hCW hgam W hW D hBhorizon hfzero hfenv hfsm hfint hfduh
      hfeqn
  -- every time is covered by its own horizon index
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (-(glueIndex t : ℝ)) (glueIndex t : ℝ) :=
    fun t => abs_le.mp (abs_le_glueIndex t)
  -- the graded Gevrey hypothesis, transported to the glued field and dropped to the radius the
  -- three `GlobalData13` consumers actually spend
  have hgev : ∀ tau : ℝ, 0 ≤ tau → ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
      GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat (momentOf (glue c) tau α) := by
    intro tau htau α hα
    rw [momentOf_glue]
    exact (hgradgev (glueIndex tau) tau (hmem tau) α hα).mono_radius
      (gevUpgradeRadius_lt_lam1 htau).le hs0.le
  -- the order-`0` block, read off the graded one at `β = 0` (`Limit.momentOf_zero`,
  -- `Limit.regProfileRhs_zero_eq`)
  have hg0 : glue c 0 = f_in 0 := by
    have h := hHzero 0
    rwa [momentOf_zero] at h
  have hgenv : ∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ) 0) (glue c t) := by
    intro t
    have h := hHenv t 0
    rwa [hsum0, momentOf_zero] at h
  have hgcont : ∀ (t : ℝ) (k : LatticeVec d), Continuous (glue c t k) :=
    fun t k => continuous_of_contDiff_chart (hHsm t k)
  have hgeqn : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => glue c s k η) (regProfileRhsZero ε W f0 t (glue c t) k η) t := by
    intro t k η
    simpa only [regProfileRhs_zero_eq, momentOf_zero] using hHeqn t 0 k η
  exact ⟨⟨hg0, hgenv, hgcont, hgeqn, hHeqn⟩,
    fun tau htau k => S3RegX_gevrey_of_gevBound htau k (hHsm tau k) (hgev tau htau),
    fun tau htau k α hα => integrable_gevrey_of_gevBound htau k (hHsm tau k) (hgev tau htau α hα),
    fun tau htau α hα => weightedCoeffSq_gevrey_of_gevBound_ne_top htau (hgev tau htau α hα),
    fun tau htau α hα => hgev tau htau α hα⟩

/-! ## The headline — the graded barrier is the only substantive order-`0` input left -/

/-- **Branch (F-iii) with its exhausting family constructed: eight of nine hypotheses
discharged.**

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

⚠ **Two conjuncts added 2026-08-29 (P22 item A1), forwarded verbatim from the bridge.** The glued
block gains the **graded** equation at every real time and every multi-index, and the implication's
consequent gains a final Gevrey-envelope clause at radius `Limit.gevUpgradeRadius Pp tau`. Both are
strengthenings — no hypothesis moves — and this file's proof is unchanged: they arrive with the
bridge's conclusion.

Faithfulness: as `Limit.globalData13_solution_fields_glued` and
`Limit.exists_global_regProfileHiSolution_of_barrier` together, strengthened by the graded equation
and the Gevrey envelope. -/
theorem exists_globalData13_solution_fields_glued_of_barrierHi {ε q0 C_W gamma : ℝ}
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
        ∧ ∀ (Pp : LDParameters d) (Ghat : ℝ),
            (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
              ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
                GevBound Pp.lam1 Pp.s Ghat (momentOf (c n) t α)) →
            (glue c 0 = f_in 0
                ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ) 0) (glue c t))
                ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (glue c t k))
                ∧ (∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
                    HasDerivAt (fun s => glue c s k η)
                      (regProfileRhsZero ε W f0 t (glue c t) k η) t)
                ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d)
                    (η : EuclideanSpace ℝ (Fin d)),
                    HasDerivAt (fun s => momentOf (glue c) s β k η)
                      (regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t)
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
              ∧ (∀ tau ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
                  GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat
                    (momentOf (glue c) tau α)) := by
  obtain ⟨c, hfzero, hfenv, hfsm, hfint, hfduh, hfeqn⟩ :=
    exists_family_regProfileHiSolution hε hq0 hCW hgam W hW D hBorder hBhorizon hSinB hbarrierHi
  exact ⟨c, hfzero, hfenv, hfsm, hfint, hfduh, hfeqn, fun _Pp _Ghat hgev =>
    globalData13_solution_fields_glued_of_family hε hq0 hCW hgam W hW D hBhorizon hfzero hfenv hfsm
      hfint hfduh hfeqn hgev⟩

end

end Limit

end LandauDamping
