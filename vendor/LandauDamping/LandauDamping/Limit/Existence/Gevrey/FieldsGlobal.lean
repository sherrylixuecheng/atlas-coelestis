import LandauDamping.Limit.Existence.Gevrey.Fields
import LandauDamping.Limit.Existence.Glue

/-!
# P20b Layer G4c — `GlobalData13`'s three solution-side fields on all of `Set.Ici 0`

Blueprint item 56, **GATE P20b-F branch (F-iii)**: the honest global form, at the glued solution of
`Limit/Existence/Glue.lean` rather than at the window-clamped local family that branch (F-i)
(`Gevrey/Fields.lean`) uses.

## What this file adds over branch (F-i), and what it costs

Branch (F-i) is unconditional and local: the three clauses on `Set.Icc 0 T'`, for the constructed
solution read at the window's nearest point. This file states them on **all** of `Set.Ici 0`, for a
field that genuinely solves `eq:reg-profile` at `α = 0` at every real time — and pays for it with
two hypotheses about the exhausting family that it does **not** discharge:

* `hgradsm` — every family member has `C^∞` velocity fibres on its own horizon `[−n, n]`;
* `hgradgev` — every family member's velocity moments of order `≤ ⌊Pp.m⌋` carry one Gevrey
  envelope `Ĝ` at radius `Pp.lam1`, uniformly on `[−n, n]`.

Both are order-`β` statements about an order-`0` construction, so neither follows from what P20a
Part C landed, and **neither is discharged in this file**: `Limit/Existence/ContinuationHi.lean`
supplies `hgradsm` by constructing a graded exhausting family, and `Gevrey/ClosureGlobal.lean`
supplies the Gevrey clause off that family. The naive shape — one graded `PicardSetupHi` covering
`[−n, n]` — is unsatisfiable because `Limit.exists_picardSetupHi` returns `r ≤ 1`, which is
`Limit.picardSetup_all_horizons_degenerate`'s failure mode one level up; the route that works
needs no graded continuation at the Gevrey level at all (see `Gevrey/ClosureGlobal.lean`'s module
docstring).

## The Gevrey hypothesis, in the form the conclusion actually spends

`hgradgev` as literally written — one constant, uniform in `n`, `t` and `α`, at the full radius
`Pp.lam1` — is strictly stronger than this file's own proof consumes, in two independent ways, and
neither strengthening is attainable from the landed Gevrey machinery. So the file states **two**
theorems: `Limit.globalData13_solution_fields_glued_of_gevBound`, which takes only the time-graded
envelope at `Limit.gevUpgradeRadius Pp τ` that the three consumers read, and the landed
`Limit.globalData13_solution_fields_glued`, unchanged, as its corollary at a constant `Ĝ`. The
first is what `Limit.gevBound_momentOf_glue` discharges; the second is what the P20b Layer G4d
wiring in `Gevrey/FieldsGlobalHi.lean` still consumes. Neither is a proof of `hgradgev`.

**The blueprint's third graded hypothesis is not needed and is not taken.** GATE P20b-F(F-iii)
listed `hgradenv` (a per-order polynomial envelope) beside the two above. Measured here: the
polynomial envelope enters the concrete chain only through item 50, which derives the Gevrey
envelope; once the Gevrey envelope is hypothesized outright, nothing downstream reads a polynomial
one. Taking it would have *strengthened* the hypotheses for no conclusion, so it is dropped and the
deviation recorded on `DEC-P20b-gevrey-fieldset`.

## Why the transport is cheap

`Limit.momentOf c t` depends on `c` only through the single field value `c t`
(`Limit.momentOf_apply`), and `Limit.glue_apply` says `glue c t = c ⌈|t|⌉₊ t` **definitionally**.
So `Limit.momentOf_glue` moves every fibre-level property from the family member at the covering
horizon to the glued field, at each fixed time, with no uniqueness or uniformity argument — the
coherence lemma `Limit.glue_coherent_of_unique` is needed only for the *solution* clauses, which
`Limit.glue_solves` supplies. Items 53–55 are then read off at `glue c` through their abstract
forms in `Gevrey/Fields.lean`.

## Interval and regime

The solution clauses hold on all of `ℝ`; the three `GlobalData13` clauses on `Set.Ici (0 : ℝ)`,
where `0 ≤ τ` is what `LandauDamping.lam_lt_lam1` needs. Every `d`, every `0 < ε`, every `0 ≤ q0`,
every `W` and equilibrium admitted by `hstep`; the truncated multi-index range
`multiIndexLeDeg d ⌊Pp.m⌋`; the weight is `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`,
matching `GlobalData13` exactly.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34 (`hreg`), H35 (`hL2`)
and H36 (`hfinA`) of `thm:P13-main`, as transcribed in
`LandauDamping/Gevrey/GlobalClosure/Data.lean`;
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`, for the family they
are asserted of; `prop:P00-continuation` for the global field itself.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Moments see one time only -/

/-- **`Limit.momentOf` reads its field at a single time.** Two fields that agree at `t` have the
same moment family at `t`, with no hypothesis on either — `momentOf c t α` is a coordinate
derivative of `c t` and nothing else.

Faithfulness: exact (helper). -/
theorem momentOf_congr_time {C C' : ℝ → MixedCoeffField d d} {t : ℝ} (h : C t = C' t) :
    momentOf C t = momentOf C' t := by
  funext α k η
  simp only [momentOf_apply, h]

/-- **The glued field's moments are the covering member's moments.** `Limit.glue_apply` is a
definitional equality, so this needs no coherence hypothesis; coherence is what makes the *choice*
of member irrelevant, and it is only the solution clauses that need that.

Faithfulness: exact (helper). -/
theorem momentOf_glue (c : ℕ → ℝ → MixedCoeffField d d) (t : ℝ) :
    momentOf (glue c) t = momentOf (c (glueIndex t)) t :=
  momentOf_congr_time (glue_apply c t)

/-! ## Item 56, branch (F-iii), at the Gevrey envelope the conclusion actually consumes -/

/-- **T3-7 — branch (F-iii) at the weaker, attainable Gevrey hypothesis.**

Identical to `Limit.globalData13_solution_fields_glued` in every respect except its Gevrey input.
That theorem asks for `hgradgev`: one constant `Ĝ`, uniform in the horizon `n`, the time `t` and the
order `α`, at the **full** radius `Pp.lam1`, on every family member. This one asks only for what the
conclusion spends — a **time-graded** constant `Ĝ : ℝ → ℝ` at the radius
`Limit.gevUpgradeRadius Pp tau = (3·Pp.lam1 + lam Pp tau)/4`, on the glued field itself.

⚠ **The two are not the same proposition, and the difference is the point.** `hgradgev` is strictly
stronger in two independent ways, and neither strengthening is attainable from the landed Gevrey
machinery: the full radius `Pp.lam1` is out of reach because the background term pays for
`Limit.gradVCoeff`'s degree-one factor `η_j` with radius (`Limit.gevGradConst` is junk at
`lam' = Pp.lam1`, `DEC-P20b-gevrey-gradient-radius`), and a constant uniform in `t` and `n` is out
of reach because the landed estimate is `G_in + |t − t0|·C_gev(T, α)`, affine in the elapsed time
with `C_gev` growing in the absolute horizon. **Nothing here proves `hgradgev`**; this theorem is
the form the three consumers accept, and `Limit.gevBound_momentOf_glue`
(`Gevrey/ClosureGlobal.lean`) is what supplies it unconditionally.

The weakening costs nothing downstream: `Limit.S3RegX_gevrey_of_gevBound`,
`Limit.integrable_gevrey_of_gevBound` and `Limit.weightedCoeffSq_gevrey_of_gevBound_ne_top` each
bind `{Ghat : ℝ}` implicitly and per call, and each is invoked at one fixed `tau`, so a
`tau`-dependent constant composes with all three with no change to them. The genuine uniformity the
first of the three does need — one constant for every `α` in `multiIndexLeDeg d ⌊Pp.m⌋` — is
retained, since `Ĝ tau` is bound outside the `α` quantifier.

`Limit.globalData13_solution_fields_glued` is the corollary at the constant function `fun _ => Ĝ`,
and keeps its exact statement.

Interval and regime: as `Limit.globalData13_solution_fields_glued` — all of `ℝ` for the four
solution clauses, `Set.Ici (0 : ℝ)` for the three `GlobalData13` clauses, the truncated range
`multiIndexLeDeg d ⌊Pp.m⌋`, the weight `sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`.

faithfulness: weaker: inherits `Limit.globalData13_solution_fields_glued`'s own disclosed
divergence — the `Set.Ici 0` form carries the barrier and exhausting-family hypotheses of
`Limit.exists_global_regProfileRhsZeroSolution` and the graded regularity of the family — with the
Gevrey hypothesis weakened from a mode-, order- and time-uniform envelope at radius `Pp.lam1` to a
time-graded envelope at the radius the conclusion consumes. -/
theorem globalData13_solution_fields_glued_of_gevBound
    {ε q0 B Sf0 C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    {c : ℕ → ℝ → MixedCoeffField d d} {Pp : LDParameters d} {Ghat : ℝ → ℝ}
    (hstep : ∀ T : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hbarrier : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 B (c n t))
    (hzero : ∀ n : ℕ, c n 0 = c_in)
    (hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
    (hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
    (heqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun s => c n s k η) (regProfileRhsZero ε W f0 t (c n t) k η) t)
    (hgradsm : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => c n t k (xToEuclidean ζ)))
    (hgev : ∀ tau : ℝ, 0 ≤ tau → ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
      GevBound (gevUpgradeRadius Pp tau) Pp.s (Ghat tau) (momentOf (glue c) tau α)) :
    (glue c 0 = c_in
        ∧ (∀ t : ℝ, EnvBound q0 B (glue c t))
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
            (mixedCoeffUncurry (momentOf (glue c) tau α)) ≠ ⊤) := by
  -- every time is covered by its own horizon index
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (-(glueIndex t : ℝ)) (glueIndex t : ℝ) :=
    fun t => abs_le.mp (abs_le_glueIndex t)
  -- the solution half: coherence from chained uniqueness, then the landed assembly
  have hcoh := glue_coherent_of_unique hstep hbarrier hcont hint hduh
  have hsol := glue_solves (Sn := fun _ => B) hcoh hzero hbarrier hcont heqn
  -- the graded smoothness, transported to the glued field at each time
  have hsm : ∀ (t : ℝ) (k : LatticeVec d),
      ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)) := by
    intro t k
    simpa only [glue_apply] using hgradsm (glueIndex t) t (hmem t) k
  refine ⟨⟨hsol.1, envBound_glue_of_barrier hbarrier, hsol.2.2.1, hsol.2.2.2⟩, ?_, ?_, ?_⟩
  · exact fun tau htau k => S3RegX_gevrey_of_gevBound htau k (hsm tau k) (hgev tau htau)
  · exact fun tau htau k α hα =>
      integrable_gevrey_of_gevBound htau k (hsm tau k) (hgev tau htau α hα)
  · exact fun tau htau α hα =>
      weightedCoeffSq_gevrey_of_gevBound_ne_top htau (hgev tau htau α hα)

/-! ## Item 56, branch (F-iii) — the three fields at the glued global solution -/

/-- **Blueprint item 56, GATE P20b-F branch (F-iii) — `GlobalData13`'s three solution-side fields
at the glued global solution, on all of `Set.Ici 0`.**

The conclusion is a conjunction of two halves. The first is the landed global headline's own
conclusion (`Limit.exists_global_regProfileRhsZeroSolution`), stated at the explicit witness
`Limit.glue c` rather than existentially: the glued field takes the datum at `t = 0`, obeys the
barrier at every time, has continuous velocity fibres, and satisfies `eq:reg-profile` at `α = 0` at
**every** real time as a genuine two-sided derivative. The second is `GlobalData13.hreg`, `hL2` and
`hfinA` for that same field, at every `τ ≥ 0` — which is the time set `GlobalData13` actually
quantifies over, and the one branch (F-i) could not reach.

⚠ **This theorem is genuinely conditional, and the two graded hypotheses are the condition.**
`hgradsm` and `hgradgev` are order-`β` facts about the exhausting family that P20a Part C's
order-`0` construction does not supply; they are assumed, not proved, and this statement does not
weaken as a result — it simply says less than an unconditional one would. Discharging them is a
graded continuation and is out of scope here (`MATH-P20-gevrey-upgrade`). Branch (F-i)
(`Limit.globalData13_solution_fields`) remains the unconditional deliverable, on a bounded interval.

⚠ **`hgradenv` is not taken.** GATE P20b-F(F-iii) listed a third graded hypothesis, the per-order
polynomial envelope. It is unused: the polynomial envelope feeds the concrete chain only through
item 50, whose output is the Gevrey envelope, and `hgradgev` supplies that directly. Dropping it
strengthens the theorem relative to the gate's own sketch.

faithfulness: weaker: the `Set.Ici 0` form inherits the barrier and exhausting-family hypotheses of
`Limit.exists_global_regProfileRhsZeroSolution`, and the graded regularity and Gevrey bounds of the
exhausting family. -/
theorem globalData13_solution_fields_glued
    {ε q0 B Sf0 C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    {c : ℕ → ℝ → MixedCoeffField d d} {Pp : LDParameters d} {Ghat : ℝ}
    (hstep : ∀ T : ℝ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
        (∀ m : LatticeVec d, Continuous (u_in m)) →
          PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hbarrier : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 B (c n t))
    (hzero : ∀ n : ℕ, c n 0 = c_in)
    (hcont : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k))
    (hint : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
    (hduh : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
    (heqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun s => c n s k η) (regProfileRhsZero ε W f0 t (c n t) k η) t)
    (hgradsm : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => c n t k (xToEuclidean ζ)))
    (hgradgev : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
      ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
        GevBound Pp.lam1 Pp.s Ghat (momentOf (c n) t α)) :
    (glue c 0 = c_in
        ∧ (∀ t : ℝ, EnvBound q0 B (glue c t))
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
            (mixedCoeffUncurry (momentOf (glue c) tau α)) ≠ ⊤) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  -- every time is covered by its own horizon index
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (-(glueIndex t : ℝ)) (glueIndex t : ℝ) :=
    fun t => abs_le.mp (abs_le_glueIndex t)
  -- the graded Gevrey hypothesis, transported to the glued field and dropped to the radius the
  -- conclusion actually consumes: this is the *only* use `hgradgev` ever had
  refine globalData13_solution_fields_glued_of_gevBound (Ghat := fun _ => Ghat)
    hstep hbarrier hzero hcont hint hduh heqn hgradsm ?_
  intro tau htau α hα
  rw [momentOf_glue]
  exact (hgradgev (glueIndex tau) tau (hmem tau) α hα).mono_radius
    (gevUpgradeRadius_lt_lam1 htau).le hs0.le

end

end Limit

end LandauDamping
