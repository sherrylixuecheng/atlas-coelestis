import LandauDamping.Limit.Existence.Barrier.MainHi
import LandauDamping.Limit.Existence.Gevrey.ClosureGlobalHi
import LandauDamping.Limit.Existence.Gevrey.FieldsGlobalHi

/-!
# P20 graded barrier, item 23 — the graded chain discharged: four headlines with **no** barrier
hypothesis

The closing file of the P20 barrier packet, and the graded twin of
`Limit/Existence/Barrier/Unconditional.lean`. `Limit/Existence/Barrier/MainHi.lean`'s
`Limit.barrier_regProfileHi` (item 22) *proves* the bi-graded a-priori barrier of
`prop:P00-continuation`; four landed headlines *assume* it, under the name `hbarrierHi`, in one
shape that is character for character the same at all four. This file composes them, and the
compositions are the concrete evidence that `MATH-P20-apriori-barrier`'s **graded** form is
genuinely discharged rather than merely asserted: none of the four theorems below carries a barrier
hypothesis at all.

GATE P20-G, branch (G-i) as decided: **all four**, not one.

    Limit.exists_family_regProfileHiSolution                       (ContinuationHi.lean)
    Limit.exists_global_regProfileHiSolution_of_barrier            (ContinuationHi.lean)
    Limit.exists_globalData13_solution_fields_glued_of_barrierHi   (Gevrey/FieldsGlobalHi.lean)
    Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev
                                                                   (Gevrey/ClosureGlobalHi.lean)

## The one piece of glue: the grading must be monotone on all of `ℝ`

Exactly as at order `0`. Each consumer asks its grading `B : ℝ → ℕ → ℝ` for `Monotone` in the
horizon on **all of `ℝ`**, while every constant of `Limit.barrierHi` turns around below `0` — the
`(1 + σ)` streaming factor changes sign and `Limit.regModeWeight` grows with `|σ|`. The honest fix
is `Limit.barrierGradeHi … σ n = Limit.barrierHi … (max σ 0) n`, landed at item 15, together with
the three slot lemmas it was built for: `Limit.barrierGradeHi_order` (`hBorder`),
`Limit.barrierGradeHi_horizon` (`hBhorizon`) and `Limit.Sin_le_barrierGradeHi` (`hSinB`).

**Nothing is weakened by the clamp**, for the reason `Limit.barrierGrade` records one grade down:
`hbarrierHi` is applied only at `σ ≥ 0` and every conclusion below is read only at
`(Limit.glueIndex t : ℝ) ≥ 0` or at a natural-number horizon `(n : ℝ) ≥ 0`, so no value below `0`
is ever used — and every conclusion below is *restated at `Limit.barrierHi` itself*, through
`Limit.barrierGradeHi_of_nonneg`, so the clamp does not appear in a single statement of this file.

## What "unconditional" means here, and what it does **not** mean

**It means: unconditional in the barrier.** `hbarrierHi` — the bi-graded restatement of
`prop:P00-continuation`'s a-priori bound, which was the graded chain's one substantive assumption
and the graded half of `MATH-P20-apriori-barrier` — is discharged by a theorem, at every one of the
four sites, and is fed into the slot by the type checker rather than by a claim in prose.

**It does not mean the theorems below are hypothesis-free**, and the list of what remains is short,
exact, and none of it is introduced here:

* the five order-`0`-inherited hypotheses of item 22 (**GATE P20-E branch (E-i)**, as decided):
  `hd : (d : ℝ) < q0` in place of the parents' `hq0 : 0 ≤ q0`
  (`MATH-P20-barrier-q0-threshold`), the conjugate symmetry of `Ŵ`, of the equilibrium and of the
  datum (`MATH-P08-Wreal`), and the datum's `L²` size `hNin`. The *solution's* own conjugate
  symmetry is proved, not assumed (`Limit.conjSymmetric_of_duhamel`);
* the standing data bundle `Limit.MomentData`, unchanged;
* for the two Gevrey bridges, their own Gevrey hypothesis, **untouched**: discharge 3 keeps
  `hgradgev`, an assumption about the *constructed* solution's Gevrey envelope, which
  `MATH-P20-gevrey-upgrade` (closed) records as not attainable in that form — the P20b Tier-3 route
  proves the time-graded envelope at `Limit.gevUpgradeRadius Pp tau` instead — and discharge 4 is
  that route's endpoint, keeping `Limit.GevData`, whose datum half is assumed mode-uniform where
  `Limit.InitialClass.hbddin` supplies it only mode by mode. Neither is a barrier hypothesis and
  neither is affected by this file;
* every disclosed narrowing of item 22 itself: the horizon grading (GATE P20-A branch (A-i)), the
  two-sided window, the a-priori graded local envelope on the quantified `w`
  (`DEC-P20-barrier-local-boundedness-graded`), and the `max 1` clamp at order `0`
  (`DEC-P20-graded-order0-clamp`). Because of the last one, these theorems are at order `0`
  strictly weaker than `Limit.exists_global_regProfileRhsZeroSolution_unconditional`, which they
  therefore **supersede nothing of**; the two are complementary, not ordered;
* the pointwise-envelope carrier itself. These are statements about `Limit.EnvBound`, not about the
  source's `X_*` (`MATH-P20-envelope-not-xlow`), and they say nothing about the unregularized
  problem.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation` /
`eq:P00-continuation` — the continuation criterion, here composed with the graded continuation
induction so that its `T_ε^max = ∞` conclusion is reached, at every velocity-moment order, with no
barrier hypothesis left over.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The barrier at the clamped grading — the single hypothesis all four discharges spend -/

/-- **Item 22 read at the globally-monotone grading `Limit.barrierGradeHi`.**

This is `Limit.barrier_regProfileHi` with its conclusion moved from `Limit.barrierHi … σ` to
`Limit.barrierGradeHi … σ`, which agree on `[0, ∞)` (`Limit.barrierGradeHi_of_nonneg`) and where
the quantifier `0 ≤ σ` puts it. It exists because the four consumers below ask for a grading that
is monotone in the horizon on **all** of `ℝ`, and the raw `Limit.barrierHi` is not — see the module
docstring.

**This term is what fills the `hbarrierHi` slot**, at all four sites, character for character.

Faithfulness: as `Limit.barrier_regProfileHi` — nothing is weakened by the clamp, which is
invisible in the conclusion at every horizon this is applied at. -/
theorem barrier_regProfileHi_grade {ε q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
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
        EnvBound q0 (barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin σ (∑ i, β i))
          (momentOf w t β) := by
  intro σ w hσ hsm hint henv hduh t ht β
  rw [barrierGradeHi_of_nonneg d hε hσ]
  exact barrier_regProfileHi hε hd hCW hgam W hW hWconj D hf0conj hinconj hNin σ w hσ hsm hint
    henv hduh t ht β

/-! ## Discharge 1 — the graded exhausting family -/

/-- **The graded exhausting family of `eq:reg-profile`, with NO barrier hypothesis.**

`Limit.exists_family_regProfileHiSolution` with its one substantive hypothesis discharged by
`Limit.barrier_regProfileHi`: for every admissible datum there is a family `c : ℕ → ℝ →
MixedCoeffField d d` whose `n`-th member solves the graded Duhamel problem on `[−n, n]` at **every**
multi-index with no truncation, takes the datum at `t = 0`, has smooth velocity fibres, an
interval-integrable graded right-hand side, and obeys

    EnvBound q₀ ( Limit.barrierHi d hε q₀ C_W γ N_in S_{f⁰} S_in (n : ℝ) (∑ i, β i) )

— a constant built from the parameters and the datum alone, graded in the horizon `n` and in the
total velocity-moment order.

**Unconditional in the barrier, and in nothing else**: see the module docstring for the exact list
of what remains (the five order-`0`-inherited hypotheses of GATE P20-E branch (E-i), and
`Limit.MomentData`).

Interval and regime: horizon `n : ℕ`, window `[−n, n]`; every `d`, every `0 < ε`, every `q₀` with
`(d : ℝ) < q₀`, every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric, every
conjugate-symmetric equilibrium and datum, every `β` with no truncation.

Faithfulness: as `Limit.barrier_regProfileHi` — weaker in its five disclosed ways, and in no other:
the horizon grading (GATE P20-A branch (A-i)), the two-sided window, the conjugate-symmetry
hypotheses and the datum's `L²` size (`MATH-P08-Wreal`), `q₀ > d`
(`MATH-P20-barrier-q0-threshold`), and the `max 1` clamp at order `0`
(`DEC-P20-graded-order0-clamp`). The barrier itself is no longer a hypothesis. -/
theorem exists_family_regProfileHiSolution_unconditional {ε q0 C_W gamma Nin : ℝ}
    {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ c : ℕ → ℝ → MixedCoeffField d d,
      (∀ (n : ℕ) (β : Fin d → ℕ), momentOf (c n) 0 β = f_in β)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
            EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) (∑ i, β i))
              (momentOf (c n) t β))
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
        ∧ ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf (c n) s β k η)
              (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg (f_in 0)) hNin
  obtain ⟨c, hzero, hbnd, hsm, hint, hduh, heqn⟩ :=
    exists_family_regProfileHiSolution (B := barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin)
      hε hq0 hCW hgam W hW D
      (fun σ => barrierGradeHi_order d hε q0 C_W gamma Nin Sf0 Sin σ)
      (fun n => barrierGradeHi_horizon d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 n)
      (fun σ n _ => Sin_le_barrierGradeHi d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 σ n)
      (barrier_regProfileHi_grade hε hd hCW hgam W hW hWconj D hf0conj hinconj hNin)
  refine ⟨c, hzero, ?_, hsm, hint, hduh, heqn⟩
  intro n t ht β
  have h := hbnd n t ht β
  rwa [barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg n)] at h

/-! ## Discharge 2 — the graded global headline -/

/-- **Global existence for `eq:reg-profile` at EVERY velocity moment, with NO barrier
hypothesis.**

`Limit.exists_global_regProfileHiSolution_of_barrier` with its one remaining mathematical
hypothesis discharged by `Limit.barrier_regProfileHi`: for every admissible datum there is a
**single** field on all of `ℝ` whose every moment takes the datum at `t = 0`, whose velocity fibres
are smooth, which satisfies `eq:reg-profile` at every real time and every multi-index as a genuine
two-sided `HasDerivAt` with **no truncation in `β`**, and which obeys the a-priori bound of
`eq:P00-continuation` at every order,

    EnvBound q₀ ( Limit.barrierHi d hε q₀ C_W γ N_in S_{f⁰} S_in ⌈|t|⌉ (∑ i, β i) )
      ( momentOf C t β ) ,

with a constant built from the parameters and the datum alone, graded through the covering horizon
`Limit.glueIndex t = ⌈|t|⌉₊` and through the total velocity-moment order.

**This is the graded twin of `Limit.exists_global_regProfileRhsZeroSolution_unconditional`, and it
supersedes nothing.** At order `0` it is strictly *weaker* than that theorem, by the `max 1` clamp
(`DEC-P20-graded-order0-clamp`); at every other order it says something that theorem cannot state.
The two are complementary.

**Why this is the concrete discharge of `MATH-P20-apriori-barrier`'s graded form.** Nothing about
the barrier is hypothesized: the hypothesis list is the standing regularity and decay of the
potential and equilibrium, the conjugate symmetries item 17 needs, the datum's budget and `L²`
size, and nothing else. The composition is what makes the claim checkable rather than asserted —
`Limit.barrier_regProfileHi` is fed into the `hbarrierHi` slot by the type checker.

**What is still restricted, and it is disclosed on the row.** `q₀ > d`
(`MATH-P20-barrier-q0-threshold`); the conjugate-symmetry hypotheses on `Ŵ`, on the equilibrium and
on the datum (`MATH-P08-Wreal`); the estimate is two-sided in time where the source states `[0, T]`;
the constant is horizon-graded (GATE P20-A branch (A-i), which is *faithful* to
`eq:P00-continuation` and a departure only from the landed hypothesis shape); and the order-`0`
value carries the `max 1` clamp. There is no `α = 0` restriction here — that is order `0`'s
(`DEC-P20-moment-construction`) and this is the graded chain.

Interval and regime: all of `ℝ`; every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every
`W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric, every conjugate-symmetric equilibrium and
datum, every `β` with no truncation.

Faithfulness: as `Limit.barrier_regProfileHi` — weaker in its five disclosed ways and in no other.
The barrier itself is no longer a hypothesis. -/
theorem exists_global_regProfileHiSolution_unconditional {ε q0 C_W gamma Nin : ℝ}
    {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ C : ℝ → MixedCoeffField d d,
      (∀ β : Fin d → ℕ, momentOf C 0 β = f_in β)
        ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
            EnvBound q0
              (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (glueIndex t : ℝ) (∑ i, β i))
              (momentOf C t β))
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ)))
        ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf C s β k η)
              (regProfileRhs ε W f0 t (momentOf C t) β k η) t := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg (f_in 0)) hNin
  obtain ⟨C, hzero, hbnd, hsm, heqn⟩ :=
    exists_global_regProfileHiSolution_of_barrier
      (B := barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin) hε hq0 hCW hgam W hW D
      (fun σ => barrierGradeHi_order d hε q0 C_W gamma Nin Sf0 Sin σ)
      (fun n => barrierGradeHi_horizon d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 n)
      (fun σ n _ => Sin_le_barrierGradeHi d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 σ n)
      (barrier_regProfileHi_grade hε hd hCW hgam W hW hWconj D hf0conj hinconj hNin)
  refine ⟨C, hzero, ?_, hsm, heqn⟩
  intro t β
  have h := hbnd t β
  rwa [barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg (glueIndex t))] at h

/-! ## Discharge 3 — the `GlobalData13` bridge, at an assumed graded Gevrey envelope -/

/-- **Branch (F-iii) with its exhausting family constructed and its barrier discharged.**

`Limit.exists_globalData13_solution_fields_glued_of_barrierHi` with `hbarrierHi` removed. What
remains conditional is `hgradgev` — the graded Gevrey envelope of the *constructed* solution — and
it is **not** a barrier hypothesis: it sits inside the conclusion as an implication, is carried
verbatim from the parent, and `MATH-P20-gevrey-upgrade` (closed) records why it is not attainable
in that form. Discharge 4 below is the route that replaces it by a hypothesis on the data alone;
this theorem is kept because the two have different conditionality and neither implies the other's
shape.

⚠ **What this does and does not remove.** It removes the a-priori barrier, at the same site and in
the same shape as discharges 1 and 2. It removes nothing from the Gevrey layer: `hgradgev` is
carried verbatim into the conclusion's last clause, exactly as in the parent.

⚠ **Two conjuncts added 2026-08-29 (P22 item A1), forwarded verbatim from the parent.** The glued
block gains the **graded** equation `HasDerivAt (fun s => momentOf (glue c) s β k η)
(regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t` at every real time and every multi-index,
and the implication's consequent gains a final Gevrey-envelope clause at radius
`Limit.gevUpgradeRadius Pp tau`, at the same `Ghat` the antecedent supplies. Both are strengthenings
— no hypothesis moves — and neither is proved here: they arrive with the parent's conclusion.

Interval and regime: all of `ℝ` for the family's six conjuncts and for the four solution clauses;
`Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses; the truncated range
`multiIndexLeDeg d ⌊Pp.m⌋`; the weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`.

Faithfulness: as `Limit.exists_globalData13_solution_fields_glued_of_barrierHi` with `hbarrierHi`
discharged — weaker in `Limit.barrier_regProfileHi`'s five disclosed ways (the horizon grading, the
two-sided window, `MATH-P08-Wreal`'s conjugate symmetries plus the datum's `L²` size,
`q₀ > d`, and the order-`0` `max 1` clamp), and in the Gevrey hypothesis `hgradgev`
(`MATH-P20-gevrey-upgrade`), which is untouched. -/
theorem exists_globalData13_solution_fields_glued_of_barrierHi_unconditional
    {ε q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ c : ℕ → ℝ → MixedCoeffField d d,
      (∀ (n : ℕ) (β : Fin d → ℕ), momentOf (c n) 0 β = f_in β)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
            EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) (∑ i, β i))
              (momentOf (c n) t β))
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
                ∧ (∀ t : ℝ, EnvBound q0
                    (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (glueIndex t : ℝ) 0) (glue c t))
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
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg (f_in 0)) hNin
  obtain ⟨c, hzero, hbnd, hsm, hint, hduh, heqn, hglue⟩ :=
    exists_globalData13_solution_fields_glued_of_barrierHi
      (B := barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin) hε hq0 hCW hgam W hW D
      (fun σ => barrierGradeHi_order d hε q0 C_W gamma Nin Sf0 Sin σ)
      (fun n => barrierGradeHi_horizon d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 n)
      (fun σ n _ => Sin_le_barrierGradeHi d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 σ n)
      (barrier_regProfileHi_grade hε hd hCW hgam W hW hWconj D hf0conj hinconj hNin)
  refine ⟨c, hzero, ?_, hsm, hint, hduh, heqn, ?_⟩
  · intro n t ht β
    have h := hbnd n t ht β
    rwa [barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg n)] at h
  · intro Pp Ghat hgev
    obtain ⟨⟨g0, genv, gcont, geqn, gheqn⟩, gA, gB, gC, ggev⟩ := hglue Pp Ghat hgev
    refine ⟨⟨g0, fun t => ?_, gcont, geqn, gheqn⟩, gA, gB, gC, ggev⟩
    have h := genv t
    rwa [barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg (glueIndex t))] at h

/-! ## Discharge 4 — the `GlobalData13` bridge, at a Gevrey hypothesis on the DATA alone -/

/-- **The packet's graded headline: branch (F-iii) with the barrier discharged and the Gevrey
hypothesis on the data alone.**

`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev` with `hbarrierHi` removed. This
is the strongest of the four, and the one to read if only one is read: its surviving hypotheses are
the standing data bundles `Limit.MomentData` and `Limit.GevData` (about `f⁰` and `f^in` alone,
never about the constructed solution), plus item 22's five order-`0`-inherited ones. **Nothing
about the barrier and nothing about the constructed solution is assumed.**

⚠ **`Limit.GevData` is not a barrier hypothesis and is untouched here.** Its datum half is assumed
mode-uniform where `Limit.InitialClass.hbddin` supplies it only mode by mode; that narrowing is
inherited verbatim from the parent and is the last remaining conditionality of the Gevrey chain
after this file.

⚠ **Two conjuncts added 2026-08-29 (P22 item A1), and unlike discharge 3 they are *derived here*.**
The glued block gains the **graded** equation at every real time and every multi-index, and the
implication's consequent gains the pointwise Gevrey envelope at radius
`Limit.gevUpgradeRadius Pp tau`. Both are strengthenings — no hypothesis moves. They are proved in
this file rather than forwarded because this discharge's parent is
`Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev`, whose bridge
`Limit.globalData13_solution_fields_glued_of_family_gev` lives in `Gevrey/ClosureGlobalHi.lean` and
therefore does not route through `Gevrey/FieldsGlobalHi.lean`'s headline, where P22 item A1 put the
two clauses. The proofs are one call each — `Limit.momentOf_glue_solves_of_family` for the equation,
`Limit.gevBound_momentOf_glue_graded` for the envelope — on the family this theorem already
exhibits, so nothing is duplicated and no estimate is repeated.

⚠ **A further conjunct added 2026-08-30 (P23 item G1), and it too is a strengthening.** The
implication's consequent now also carries the **radius-free** graded envelope, at every `lam'` with
`0 ≤ lam' < Pp.lam1`, forwarded verbatim from the bridge. Freeing the radius is what makes a
*window-uniform* Gevrey envelope possible (`Limit.gevWindow_of_solution`,
`Limit/GlobalData/GevWindow.lean`): the landed radius `Limit.gevUpgradeRadius Pp tau` moves with
`tau`, so no single `GevBound` covers an interval of times until it is freed. No hypothesis moves.

⚠ **The Gevrey constant here is `tau`-graded, not uniform**, and that is not a defect: it is
`Limit.gevFamilyConst … tau …` read at the covering horizon's slice of `Limit.barrierHi`, which is
what `Limit.gevBound_momentOf_glue_graded` proves and what the three `GlobalData13` consumers
already spend (each binds its constant implicitly and is invoked at one fixed `tau`). Discharge 3's
corresponding clause *is* uniform, because there the antecedent `hgradgev` hands it a uniform `Ghat`
outright; the two clauses are therefore not the same proposition, and neither implies the other.

Interval and regime: all of `ℝ` for the family's six conjuncts and for the four solution clauses;
`Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses; the truncated range
`multiIndexLeDeg d ⌊Pp.m⌋`; the weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`.

Faithfulness: as `Limit.exists_globalData13_solution_fields_glued_of_barrierHi_gev` with
`hbarrierHi` discharged — weaker in `Limit.barrier_regProfileHi`'s five disclosed ways (the horizon
grading, the two-sided window, `MATH-P08-Wreal`'s conjugate symmetries plus the datum's `L²` size,
`q₀ > d`, and the order-`0` `max 1` clamp), and in `Limit.GevData`'s mode-uniform datum half. -/
theorem exists_globalData13_solution_fields_glued_of_barrierHi_gev_unconditional
    {ε q0 C_W gamma Nin : ℝ} {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε) (hd : (d : ℝ) < q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin) :
    ∃ c : ℕ → ℝ → MixedCoeffField d d,
      (∀ (n : ℕ) (β : Fin d → ℕ), momentOf (c n) 0 β = f_in β)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
            EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (n : ℝ) (∑ i, β i))
              (momentOf (c n) t β))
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
                ∧ (∀ t : ℝ, EnvBound q0
                    (barrierHi d hε q0 C_W gamma Nin Sf0 Sin (glueIndex t : ℝ) 0) (glue c t))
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
                  GevBound (gevUpgradeRadius Pp tau) Pp.s
                    (gevFamilyConst d hε Pp (gevUpgradeRadius Pp tau)
                      ((glueIndex tau : ℕ) : ℝ) C_W
                      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0)
                      Gf0 Gin tau
                      (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
                    (momentOf (glue c) tau α))
              ∧ (∀ lam' : ℝ, 0 ≤ lam' → lam' < Pp.lam1 → ∀ tau ∈ Set.Ici (0 : ℝ),
                  ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
                    GevBound lam' Pp.s
                      (gevFamilyConst d hε Pp lam' ((glueIndex tau : ℕ) : ℝ) C_W
                        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) 0)
                        Gf0 Gin tau
                        (barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)))
                      (momentOf (glue c) tau α)) := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg (f_in 0)) hNin
  obtain ⟨c, hzero, hbnd, hsm, hint, hduh, heqn, hglue⟩ :=
    exists_globalData13_solution_fields_glued_of_barrierHi_gev
      (B := barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin) hε hq0 hCW hgam W hW D
      (fun σ => barrierGradeHi_order d hε q0 C_W gamma Nin Sf0 Sin σ)
      (fun n => barrierGradeHi_horizon d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 n)
      (fun σ n _ => Sin_le_barrierGradeHi d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 σ n)
      (barrier_regProfileHi_grade hε hd hCW hgam W hW hWconj D hf0conj hinconj hNin)
  -- the GRADED equation at the glued field. Its bridge lives in `Gevrey/ClosureGlobalHi.lean`, so
  -- it is not carried by the theorem obtained above; it is read off the same family here.
  have hHi := momentOf_glue_solves_of_family hε hq0 hCW hgam W hW D
    (fun n => barrierGradeHi_horizon d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 n)
    hzero hbnd hsm hint hduh heqn
  -- the clamp is invisible at the covering horizon, which is a natural number
  have hfun : ∀ tau : ℝ,
      barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ)
        = barrierHi d hε q0 C_W gamma Nin Sf0 Sin ((glueIndex tau : ℕ) : ℝ) := by
    intro tau
    funext n
    exact barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg (glueIndex tau)) n
  refine ⟨c, hzero, ?_, hsm, hint, hduh, heqn, ?_⟩
  · intro n t ht β
    have h := hbnd n t ht β
    rwa [barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg n)] at h
  · intro Pp Gf0 Gin GD
    obtain ⟨⟨g0, genv, gcont, geqn⟩, gA, gB, gC, gat⟩ := hglue Pp Gf0 Gin GD
    refine ⟨⟨g0, fun t => ?_, gcont, geqn, hHi.2.2.2⟩, gA, gB, gC,
      fun tau htau α hα => ?_, fun lam' hlam0 hlt tau htau α hα => ?_⟩
    · have h := genv t
      rwa [barrierGradeHi_of_nonneg d hε (Nat.cast_nonneg (glueIndex t))] at h
    · have hg := gevBound_momentOf_glue_graded
        (B := barrierGradeHi d hε q0 C_W gamma Nin Sf0 Sin) hε hq0 hCW hgam hW D GD
        (fun σ => barrierGradeHi_order d hε q0 C_W gamma Nin Sf0 Sin σ)
        (fun σ n _ => Sin_le_barrierGradeHi d hε hq0 hCW.le D.sf0_nonneg D.sin_nonneg hNin0 σ n)
        hbnd hduh htau hα
      rwa [hfun tau] at hg
    · -- the radius-free companion (P23 item G1), forwarded off the graded bridge
      have hg := gat lam' hlam0 hlt tau htau α hα
      rwa [hfun tau] at hg

end

end Limit

end LandauDamping
