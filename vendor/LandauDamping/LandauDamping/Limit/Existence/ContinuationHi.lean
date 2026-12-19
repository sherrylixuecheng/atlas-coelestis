import LandauDamping.Limit.Existence.ExtendHi
import LandauDamping.Limit.Existence.Glue

/-!
# P20b "Tier 2", File 2 — the graded exhausting family, and the graded global headline

The graded twin of `Limit/Existence/Continuation.lean`. `Limit/Existence/ExtendHi.lean` lengthens a
graded Duhamel-from-`0` solution by one step at each end; this file iterates that step to every
radius, assembles an **exhausting family** `c : ℕ → ℝ → MixedCoeffField d d` covering `[−n, n]` at
every `n`, and glues it into a single field on all of `ℝ` whose **every** velocity moment solves
`eq:reg-profile`.

## What is graded and what is not

Nothing about the *glue* is regraded. `Limit.glue`, `Limit.glueIndex`, `Limit.glue_apply` and
`Limit.glue_eq_of_le` (`Limit/Existence/Glue.lean`) are reused verbatim, and so is order-`0`
coherence `Limit.glue_coherent_of_unique_graded`. The reason is the one this packet runs on
throughout: `Limit.momentOf c t β` is a functional of the single value `c t`, so an equality of
*fields* `c m t = c n t` transports to `momentOf (c m) t β = momentOf (c n) t β` **at every `β` at
once** (`Limit.momentOf_coherent_of_unique`). **Coherence of the graded family needs no graded
uniqueness theory** — no analogue of `Limit.duhamel_unique_long` is built here, and none is needed.

## The induction, and why it closes

`Limit.exists_duhamelHi_extend` lengthens by `r` at each end. `Limit.exists_duhamelHi_radius`
iterates it to radius `j·r` by induction on `j`, and `Limit.exists_duhamelHi_on_Icc` reaches any
prescribed `ρ` at `j := ⌈ρ/r⌉₊`. The two facts that make the induction close are the graded twins of
order `0`'s:

* **The step length does not shrink.** `Limit.exists_picardSetupHi` produces, at each *absolute*
  horizon `T`, one `r > 0` valid at **every** base time with `|t0| + r ≤ T`. That is GATE P20a-A
  branch (A-i)'s payoff, inherited one grade up (`HiSetup.lean`'s `∃ r, … ∀ t0`, never `∀ t0, ∃ r`).
* **The budget does not grow.** Each step lands in the graded budget
  `Limit.momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B`, and the graded barrier `hbarrierHi` pulls it
  back to `B` before the next step starts. Without that, the induction would restart from a strictly
  larger budget function at every step.

At horizon `n : ℕ` the local theory is run at absolute horizon `T := n + 1`, which leaves room for
the last step because `Limit.exists_picardSetupHi` returns `r ≤ 1`.

## The datum-uniform graded step family

`Limit.exists_picardSetupHi` returns a setup for the **one** datum carried by the `Limit.MomentData`
it is given, whereas the continuation induction restarts at a *new* datum (the previous solution's
moments at the junction) at every step. Order `0` has this uniformity in the statement already
(`Limit.exists_picardSetup` quantifies over `u_in` inside the `∃ r`); the graded statement does not.
`Limit.PicardSetupHi.retarget` supplies it: every numeric field of a graded setup is a function of
`(d, ε, q0, r, T, C_W, S0, Sf0, Sin)` and of the *budgets* only — the datum enters exactly two
fields, `hbase.hin` and `hbase.hincont` — so a setup transplants to any datum with the same graded
standing data. `Limit.exists_stepFamilyHi` is the resulting datum-uniform form, and it is what
`hstepHi` asks for.

⚠ Both belong, long-term, next to `Limit.PicardSetupHi` in `Limit/Existence/HiSetup.lean`; they are
declared here because that file is not this packet's to edit.

## What is still hypothesized

Exactly one thing: the **graded barrier** `hbarrierHi`, the bi-graded restatement of
`MATH-P20-apriori-barrier` that order `0`'s own landed headline already carries. It is quantified
over *all* graded Duhamel-from-`0` solutions with the datum `f^in`, not over the constructed one,
which is what keeps it from being circular. Its shape, after both 2026-08-28 gates:

    B : ℝ → ℕ → ℝ,  monotone in each slot,
    ∀ σ ≥ 0, ∀ w, (w's velocity fibres are smooth on [−σ, σ])
                → (every moment's right-hand side is interval-integrable from 0 there)
                → (∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β))
                → (every moment of w solves Duhamel from 0 there with datum f^in)
                → ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (B σ (∑ β)) (momentOf w t β)

`Limit.barrierHi_of_zero_potential` shows it is not vacuous: at `W = 0` it holds outright, at every
datum and every equilibrium, so `Limit.exists_global_regProfileHiSolution_of_barrier`'s whole
hypothesis bundle is satisfiable with **no** constraint on the datum or the equilibrium
(`Limit.exists_global_regProfileHiSolution_of_barrier_nonvacuous`) — `run_acceleration.md` §7/§8.4,
the graded analogue of `Limit.barrier_of_zero_potential`.

## ⚠ Both gradings, and the `Sin`/`B` decoupling (GATE P20-A branch (A-i), 2026-08-28)

The landed `hbarrierHi` was graded by the velocity-moment **order** and not by the horizon: one
envelope ball serving every finite window at once. `eq:P00-continuation`'s constant *grows* with
the horizon — through the `(1 + T)^N` inside `lem:P00-field-bound`'s own constant, and again
through `∫_0^T b ≤ b̄T` — so the horizon-uniform form was a strictly stronger theorem than the
source proves, and nothing in the tree discharged it away from `W = 0`. The barrier is now
**bi-graded**, `B : ℝ → ℕ → ℝ`: the order grading was right and is not undone, the horizon grading
was dropped as redundant and it is not redundant. The headline's conclusion is correspondingly
`EnvBound q0 (B (glueIndex t) (∑ β))` — the same trade `Limit.gevFamilyConst`'s `Ĝ` already makes
one layer up. Nothing in the graded continuation argument resisted it: signature edits plus
`Limit.EnvBound.mono` insertions.

**The one structural item is the decoupling.** Every landed call site passed
`D : MomentData d q0 Sf0 B f0 f_in` — the barrier *was* the datum's own budget argument. Under
`B : ℝ → ℕ → ℝ` that no longer typechecks, and partially applying `B` at a fixed horizon would
silently reinstate the single horizon. The datum's budget is therefore its own function
`Sin : ℕ → ℝ` (`Limit.MomentData`'s existing independent slot) and `hSinB : ∀ σ n, 0 ≤ σ →
Sin n ≤ B σ n` bridges. `Limit.momentBudget`, `Limit.gevRhsConst` and `Limit.PicardSetupHi` needed
no definitional change; only the call sites did (`DEC-P20-barrier-horizon-uniform`).

A visible consequence at the coherence step: the family's zeroth-moment envelope now moves with the
horizon, so order-`0` coherence is `Limit.glue_coherent_of_unique_graded` fed by
`Limit.exists_stepFamily_all_radii`, not the single-constant `Limit.glue_coherent_of_unique` fed by
`Limit.exists_stepFamily`. Neither of those two is used by this file any more.

## ⚠ The barrier's `w` carries regularity (GATE P20-C branch (C-i), 2026-08-28)

`hbarrierHi` also gained two conjuncts ahead of the Duhamel identity: **smoothness** of the velocity
fibres (the graded class's own `hsm` field, not mere continuity) and interval-integrability of the
order-`β` right-hand side at every `β`. The landed form asked for the envelope bound at an arbitrary
`w` with no regularity at all, which is more than `prop:P00-continuation` proves and, worse, is a
hypothesis about fields for which the Duhamel identity does not mean what it says — Lean's
`∫ s in 0..t` returns `0` on a non-integrable integrand. Two added conjuncts on a hypothesis is a
strict weakening of it, so every theorem below is strictly stronger in that respect. Both facts are
free at all three applications, from a `Limit.RegIterHi` in hand
(`DEC-P20-barrier-regularity-hypotheses`).

## ⚠ The barrier's `w` carries an a-priori graded envelope (GATE P20-C branch (C-i′), 2026-08-29)

`hbarrierHi` gained a **third** conjunct in the same position, still ahead of the Duhamel identity:
`∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)` — some graded envelope on
the window, with `S` existentially bound and **absent from the conclusion**. This is the graded
mirror of the order-`0` slot branch (C-i′) added to `Limit/Existence/{Extend,Continuation}.lean` on
the same day, and it is the Lean transcription of the source's standing `f_ε ∈ C([0,T]; X_*)`:
`prop:P00-continuation` is a *continuation criterion* for a solution already in the Banach space,
not a statement about an arbitrary function satisfying the integral identity. Without it the two
C-i conjuncts leave `Limit.envSup q0 (w ·)` merely lower semicontinuous — possibly `+∞` at every
positive time — and the openness half of the envelope Grönwall's continuous induction has no input.
It is order-graded, not a single real, because the envelope of a `β`-th moment is not the envelope
of the field; its shape is fixed by `Limit.RegIterHi.henv`, which it reproduces verbatim. Free at
all three applications from the same `Limit.RegIterHi` in hand
(`DEC-P20-barrier-local-boundedness-graded`).

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `W` with `C_W > 0` and `γ ≥ 1`, every
`β : Fin d → ℕ` with **no truncation**, every datum inside its own budget `Sin`.
`Limit.exists_duhamelHi_radius`/`Limit.exists_duhamelHi_on_Icc` are stated at a fixed absolute
horizon `T` with the radius bounded by it, and read the barrier at that one horizon; the family and
the headline quantify over all horizons.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`.
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`.
`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The graded step family, uniform in the restart datum -/

/-- **A graded setup transplants to any datum with the same graded standing data.**

`Limit.PicardSetupHi`'s five fields split cleanly: `htop`, `hzero`, `hone` and eleven of `hbase`'s
fifteen fields are inequalities between the numeric parameters `(ε, q0, r, T, C_W, S0, Sf0 0,
Sin 0)`, in which the datum does not occur at all; the datum occurs only in `hbase.hin`,
`hbase.hincont` and `hdata`. Supplying a new `Limit.MomentData` at the same budgets therefore
rebuilds the whole bundle with no new estimate.

This is what makes a continuation restart free: the wings of a stitch start from the previous
solution's moments at the junction, a *different* datum from the one the setup was produced for.

Faithfulness: exact (helper). -/
theorem PicardSetupHi.retarget {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in g_in : (Fin d → ℕ) → MixedCoeffField d d}
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (D : MomentData d q0 Sf0 Sin f0 g_in) :
    PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 g_in where
  hbase :=
    { hε := P.hbase.hε
      hq0 := P.hbase.hq0
      hr := P.hbase.hr
      hwin := P.hbase.hwin
      hS := P.hbase.hS
      hCW := P.hbase.hCW
      hgam := P.hbase.hgam
      hW := P.hbase.hW
      hf0 := P.hbase.hf0
      hSf0 := P.hbase.hSf0
      hf0cont := P.hbase.hf0cont
      hin := D.hinenvZero
      hincont := D.hincont
      hball := P.hbase.hball
      hcontr := P.hbase.hcontr }
  hdata := D
  htop := P.htop
  hzero := P.hzero
  hone := P.hone

/-- **The graded step family, uniform in the restart datum** — the graded twin of
`Limit.exists_stepFamily` (`Limit/Existence/Glue.lean`), and the exact shape
`Limit.exists_duhamelHi_extend`'s `hstepHi` hypothesis asks for.

`Limit.exists_picardSetupHi` at the given standing data supplies one `r ≤ 1`, valid at every base
time admissible for the absolute horizon `T`; `Limit.PicardSetupHi.retarget` then moves the setup to
any other datum inside the same graded budget `Sin`.

⚠ The datum-uniformity is *not* an extra estimate: the `r` `Limit.exists_picardSetupHi` exhibits is
a `min` of five quantities built from `(ε, q0, T, C_W, Sf0 0, Sin 0)` alone. Only the shape of the
landed statement (one `MomentData`, hence one datum) hides that, which is why this restatement
exists.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_stepFamilyHi {ε q0 C_W gamma T : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (D : MomentData d q0 Sf0 Sin f0 f_in) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ g_in : (Fin d → ℕ) → MixedCoeffField d d, IsVelocityMomentFamily g_in →
        (∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => g_in 0 m (xToEuclidean ζ))) →
        (∀ α : Fin d → ℕ, EnvBound q0 (Sin (∑ i, α i)) (g_in α)) →
          PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin (Sin 0 + 1) W f0 g_in := by
  obtain ⟨r, hr0, hr1, hP⟩ := exists_picardSetupHi (T := T) hε hq0 hCW hgam hW D
  refine ⟨r, hr0, hr1, fun t0 hwin g_in hvel hsm henv => ?_⟩
  exact (hP t0 hwin).retarget
    ⟨D.hf0vel, D.hf0sm, D.hf0env, D.hf0mono, hvel, hsm, henv, D.hinmono⟩

/-! ## Item Cg6 — from the graded Duhamel identity to the graded equation -/

/-- **A graded Duhamel-from-`0` solution in the graded iterate class satisfies `eq:reg-profile` at
every velocity moment**, at every *interior* time of its interval, as a genuine two-sided
`HasDerivAt`.

`intervalIntegral.integral_hasDerivAt_right` applied to the graded Duhamel identity: the order-`β`
integrand is interval-integrable
(`Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf`) and continuous at the endpoint
(`Limit.continuousOn_regProfileRhs_time`), both of which the graded class supplies at every order.
The derivative is transported back to the moment itself by `HasDerivAt.congr_of_eventuallyEq`, the
`EventuallyEq` coming from the Duhamel identity on the **open** interval.

⚠ This is *not* `Limit.momentOf_picardLimitZero_hasDerivAt`, which proves the same conclusion for
the constructed Picard limit. The field the continuation induction produces is a **stitch** of
Picard limits, so the fundamental-theorem argument is needed one level up — exactly as order `0`'s
`Limit.hasDerivAt_of_duhamel` is needed one level up from `Limit.picardLimitZero_hasDerivAt`.

⚠ The equilibrium's continuity is needed at **every** multi-index, not only at `0`: the graded
integrand's background term reads `Limit.gradVCoeff f0 β`, which sees `f0 β` and `f0 (β − e_j)`.

Interval and regime: the open interval `(−ρ, ρ)` with `0 ≤ ρ`; every `d`, every `0 < ε`, every
`0 ≤ q0`, every `β` with no truncation.

Faithfulness: exact — `eq:reg-profile`'s `β`-th moment equation, on `(−ρ, ρ)` instead of
`[0, ∞)`. -/
theorem momentOf_hasDerivAt_of_duhamelHi {ε q0 ρ : ℝ} {S L : ℕ → ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hρ : 0 ≤ ρ) (W : LatticeVec d → ℂ) {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), Continuous (f0 γ m))
    {c : ℝ → MixedCoeffField d d} (hc : RegIterHi q0 S L 0 ρ c)
    (hduh : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf c t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf c s) β k η)
    {t : ℝ} (ht : t ∈ Set.Ioo (-ρ) ρ) (β : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => momentOf c s β k η)
      (regProfileRhs ε W f0 t (momentOf c t) β k η) t := by
  have htw : t ∈ Set.Icc (-ρ) ρ := Set.Ioo_subset_Icc_self ht
  have hcontOn : ContinuousOn (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η)
      (Set.Icc (0 - ρ) (0 + ρ)) :=
    continuousOn_regProfileRhs_time hε hq0 W hc hf0cont β k η
  rw [window_zero] at hcontOn
  have hIcc : Set.Icc (-ρ) ρ ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hIoo : Set.Ioo (-ρ) ρ ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have hcontAt : ContinuousAt (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η) t :=
    hcontOn.continuousAt hIcc
  have hint : IntervalIntegrable
      (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η) volume 0 t :=
    RegIterHi.intervalIntegrable_regProfileRhs_momentOf hε hq0 hρ W hc hf0cont β k η
      (by rw [window_zero]; exact htw)
  have hmeas : StronglyMeasurableAtFilter
      (fun s => regProfileRhs ε W f0 s (momentOf c s) β k η) (nhds t) volume :=
    ⟨Set.Ioo (-ρ) ρ, hIoo,
      (hcontOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hadd := hFTC.const_add (f_in β k η)
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [hIoo] with s hs
  exact hduh s (Set.Ioo_subset_Icc_self hs) β k η

/-! ## Item Cg7 — iterating the graded extension step to radius `j·r` -/

/-- **Every radius of the form `j·r` below the absolute horizon is reached, at every order**, by
induction on the number of steps `j : ℕ`.

Base case: the constant family `fun _ => f^in_0`, whose window is the single point `{0}`. Its
moments are the naming family itself (`Limit.momentOf_const_of_isVelocityMomentFamily`), so the
graded Duhamel identity is `intervalIntegral.integral_same` and the graded Lipschitz field is the
trivial `0 ≤ 0` at every `β`. The one thing the base case needs beyond order `0`'s is that the datum
sits inside the *budget* and not merely inside the barrier — `Limit.PicardSetupHi.sin_le_budget`,
read off a setup at base time `0`, which is what `hrT` is for.

Step: `Limit.exists_duhamelHi_extend` at `ρ := j·r`, admissible because `(j + 1)·r ≤ T`.

⚠ The step length `r` and the graded budget are the **same** at every `j`; see the module docstring.

⚠ **`hbarrierHi` is asked for only at horizons `σ ≤ T`** (GATE P20-A branch (A-i), graded form).
Every application inside the induction is at `σ ∈ {j·r, (j+1)·r}`, all `≤ T`, so nothing is lost;
the single order-graded `B : ℕ → ℝ` is the value at `T` of the bi-graded barrier that
`Limit.exists_family_regProfileHiSolution` carries (`MATH-P20-apriori-barrier`,
`DEC-P20-barrier-horizon-uniform`).

⚠ **`hbarrierHi` additionally asks its `w` for smooth velocity fibres, an interval-integrable
graded right-hand side at every order, and an a-priori graded envelope on the window with some
`S : ℕ → ℝ`** (GATE P20-C branches (C-i) and (C-i′)). This theorem consumes the
hypothesis only by handing it to `Limit.exists_duhamelHi_extend`, which supplies all three conjuncts
from the graded class it already has — the third is `Limit.RegIterHi.henv` verbatim
(`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness-graded`). The
equilibrium's
continuity at every multi-index, which `Limit.exists_duhamelHi_extend` now takes explicitly, is read
off the base-time-`0` setup this proof already builds for `Limit.PicardSetupHi.sin_le_budget` — so
no hypothesis is added here.

Interval and regime: `0 ≤ r`, `r ≤ T`, `(j : ℝ)·r ≤ T`; every `d`, every `0 < ε`, every `0 ≤ q0`,
every `β` with no truncation. The class constants are the graded budget
`Limit.momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B` and its Lipschitz function
`Limit.rhsMomentBound`, both at the absolute horizon `T`.

Faithfulness: weaker: the a-priori bound of `prop:P00-continuation` is a hypothesis (`hbarrierHi`,
the graded restatement of `MATH-P20-apriori-barrier`) rather than a theorem. Unlike order
`0`'s `Limit.exists_duhamel_radius` this is **not** restricted to `α = 0` and **not** truncated in
`β`. -/
theorem exists_duhamelHi_radius {ε q0 C_W gamma T r : ℝ} {B Sf0 : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hr : 0 ≤ r) (hrT : r ≤ T)
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hinvel : IsVelocityMomentFamily f_in)
    (hinsm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f_in 0 m (xToEuclidean ζ)))
    (hin : ∀ α : Fin d → ℕ, EnvBound q0 (B (∑ i, α i)) (f_in α))
    (hstepHi : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ g_in : (Fin d → ℕ) → MixedCoeffField d d,
      IsVelocityMomentFamily g_in →
      (∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => g_in 0 m (xToEuclidean ζ))) →
      (∀ α : Fin d → ℕ, EnvBound q0 (B (∑ i, α i)) (g_in α)) →
        PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 B (B 0 + 1) W f0 g_in)
    (hbarrierHi : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ T →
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
      ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, EnvBound q0 (B (∑ i, β i)) (momentOf w t β))
    (j : ℕ) (hjT : (j : ℝ) * r ≤ T) :
    ∃ u : ℝ → MixedCoeffField d d,
      RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
          (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
            (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) 0 ((j : ℝ) * r) u
        ∧ (∀ t ∈ Set.Icc (-((j : ℝ) * r)) ((j : ℝ) * r), ∀ β : Fin d → ℕ,
            EnvBound q0 (B (∑ i, β i)) (momentOf u t β))
        ∧ ∀ t ∈ Set.Icc (-((j : ℝ) * r)) ((j : ℝ) * r), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            momentOf u t β k η
              = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf u s) β k η := by
  -- the datum sits inside the *budget*, not merely inside the barrier: one setup at base time `0`
  have hwin0 : |(0 : ℝ)| + r ≤ T := by rw [abs_zero]; linarith
  have hP0 := hstepHi 0 hwin0 f_in hinvel hinsm hin
  have hbud : ∀ n : ℕ, B n ≤ momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B n :=
    hP0.sin_le_budget
  -- the same setup carries the equilibrium's continuity at every multi-index, which GATE P20-C's
  -- integrability conjunct makes an explicit hypothesis of `Limit.exists_duhamelHi_extend`
  have hf0cont : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), Continuous (f0 γ m) := hP0.hdata.hf0contAll
  induction j with
  | zero =>
      refine ⟨fun _ => f_in 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro t _ m
        exact hinsm m
      · intro t _ β
        rw [momentOf_const_of_isVelocityMomentFamily hinvel]
        exact (hin β).mono (hbud _)
      · intro t ht t' ht' β
        have h1 : t = 0 := le_antisymm (by simpa using ht.2) (by simpa using ht.1)
        have h2 : t' = 0 := le_antisymm (by simpa using ht'.2) (by simpa using ht'.1)
        subst h1
        subst h2
        intro k η
        simp
      · intro t _ β
        rw [momentOf_const_of_isVelocityMomentFamily hinvel]
        exact hin β
      · intro t ht β k η
        have h1 : t = 0 := le_antisymm (by simpa using ht.2) (by simpa using ht.1)
        subst h1
        rw [intervalIntegral.integral_same, add_zero,
          momentOf_const_of_isVelocityMomentFamily hinvel]
  | succ j ih =>
      have hcast : ((j + 1 : ℕ) : ℝ) * r = (j : ℝ) * r + r := by
        push_cast
        ring
      rw [hcast] at hjT
      have hjr0 : (0 : ℝ) ≤ (j : ℝ) * r := mul_nonneg (Nat.cast_nonneg j) hr
      obtain ⟨u, hclass, _, hduh⟩ := ih (by linarith)
      obtain ⟨v, _, hvclass, hvenv, hvduh⟩ :=
        exists_duhamelHi_extend hε hq0 hr hf0cont hstepHi hbarrierHi hjr0 hjT hclass hduh
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [hcast]
        exact hvclass
      · rw [hcast]
        exact hvenv
      · rw [hcast]
        exact hvduh

/-! ## Item Cg8 — every radius below the absolute horizon -/

/-- **Every radius `ρ` with `ρ + r ≤ T` is reached, at every order.** Take `j := ⌈ρ/r⌉₊` steps: then
`ρ ≤ j·r` (`Nat.le_ceil`) and `j·r < ρ + r ≤ T` (`Nat.ceil_lt_add_one`, at `r > 0`), so
`Limit.exists_duhamelHi_radius` applies at `j` and the solution is restricted from radius `j·r`
down to `ρ` — one `Set.Icc` inclusion, plus `Limit.RegIterHi.mono_radius` for the graded class.

Interval and regime: `0 < r`, `0 ≤ ρ`, `ρ + r ≤ T`; every `d`, every `0 < ε`, every `0 ≤ q0`, every
`β` with no truncation. `hbarrierHi` is asked for only at horizons `σ ≤ T`, and only for `w` with
smooth velocity fibres, an interval-integrable graded right-hand side and an a-priori graded
envelope on the window, exactly as in `Limit.exists_duhamelHi_radius`
(`DEC-P20-barrier-horizon-uniform`, `DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-barrier-local-boundedness-graded`).

Faithfulness: as `Limit.exists_duhamelHi_radius`. -/
theorem exists_duhamelHi_on_Icc {ε q0 C_W gamma T r : ℝ} {B Sf0 : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hr : 0 < r)
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hinvel : IsVelocityMomentFamily f_in)
    (hinsm : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f_in 0 m (xToEuclidean ζ)))
    (hin : ∀ α : Fin d → ℕ, EnvBound q0 (B (∑ i, α i)) (f_in α))
    (hstepHi : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ g_in : (Fin d → ℕ) → MixedCoeffField d d,
      IsVelocityMomentFamily g_in →
      (∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => g_in 0 m (xToEuclidean ζ))) →
      (∀ α : Fin d → ℕ, EnvBound q0 (B (∑ i, α i)) (g_in α)) →
        PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 B (B 0 + 1) W f0 g_in)
    (hbarrierHi : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ T →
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
      ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, EnvBound q0 (B (∑ i, β i)) (momentOf w t β))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρT : ρ + r ≤ T) :
    ∃ u : ℝ → MixedCoeffField d d,
      RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
          (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
            (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) 0 ρ u
        ∧ (∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ,
            EnvBound q0 (B (∑ i, β i)) (momentOf u t β))
        ∧ ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            momentOf u t β k η
              = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf u s) β k η := by
  set j : ℕ := ⌈ρ / r⌉₊ with hj
  have hdiv0 : (0 : ℝ) ≤ ρ / r := div_nonneg hρ hr.le
  have hge : ρ ≤ (j : ℝ) * r := by
    have h := Nat.le_ceil (ρ / r)
    rw [hj]
    exact (div_le_iff₀ hr).mp h
  have hlt : (j : ℝ) * r < ρ + r := by
    have h : ((⌈ρ / r⌉₊ : ℕ) : ℝ) < ρ / r + 1 := Nat.ceil_lt_add_one hdiv0
    have hmul : ((⌈ρ / r⌉₊ : ℕ) : ℝ) * r < (ρ / r + 1) * r := mul_lt_mul_of_pos_right h hr
    have hcan : (ρ / r + 1) * r = ρ + r := by field_simp
    rw [hj]
    linarith [hmul, hcan.le, hcan.ge]
  obtain ⟨u, hclass, henv, hduh⟩ :=
    exists_duhamelHi_radius hε hq0 hr.le (by linarith) hinvel hinsm hin hstepHi hbarrierHi j
      (by linarith)
  have hsub : Set.Icc (-ρ) ρ ⊆ Set.Icc (-((j : ℝ) * r)) ((j : ℝ) * r) :=
    Set.Icc_subset_Icc (by linarith) hge
  exact ⟨u, hclass.mono_radius hge, fun t ht => henv t (hsub ht), fun t ht => hduh t (hsub ht)⟩

/-! ## Item Cg9 — the graded exhausting family, constructed -/

/-- **The graded exhausting family, constructed.** For every `n : ℕ` there is a field on `[−n, n]`
whose **every** velocity moment takes the datum at `t = 0`, obeys the graded barrier, and solves
`eq:reg-profile` at every interior time — with smooth velocity fibres and an interval-integrable
graded integrand.

At each `n` the graded local theory is run at absolute horizon `T := n + 1`:
`Limit.exists_stepFamilyHi` returns a step length `r ≤ 1` uniform in the base time *and in the
restart datum*, and `Limit.exists_duhamelHi_on_Icc` at `ρ := n` applies because `n + r ≤ n + 1`.
The family is then chosen with `choose`.

**The second and third conjuncts are exactly GATE P20b-F(F-iii)'s `hgradenv` and `hgradsm`**, at
every `n`, discharged unconditionally except for the graded barrier. A caller instantiating
(F-iii)'s statement supplies this theorem's output instead of hypothesizing them.

⚠ **The barrier is bi-graded** (GATE P20-A branch (A-i), graded form, 2026-08-28): `B : ℝ → ℕ → ℝ`,
read at the horizon `σ` **and** at the total velocity-moment order `∑ β`, monotone in each slot.
The landed shape graded by the order alone, i.e. one envelope ball serving every finite window at
once — strictly stronger than `prop:P00-continuation`, whose constant grows with the horizon
(the `(1+T)^N` of `lem:P00-field-bound` and again `∫_0^T b ≤ b̄T`), and dischargeable nowhere in the
tree but at `W = 0`. Both gradings are needed: the order grading is what `Limit.RegIterHi` runs on
and is not being undone, and the horizon grading is what the source proves
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

**Where each value of `B` is read.** The continuation machinery at horizon `n` runs at the *one*
order-graded function `B (n + 1)` — the barrier at its absolute horizon — obtained from the
bi-graded barrier by `Limit.EnvBound.mono` against `hBhorizon`; that is why
`Limit.exists_duhamelHi_extend`, `Limit.exists_duhamelHi_radius` and
`Limit.exists_duhamelHi_on_Icc` keep a single `B : ℕ → ℝ` and merely restrict their `hbarrierHi` to
`σ ≤ T`. The member's *stated* envelope is then sharpened back to `B n` by one further application
of the barrier to the solution just built — legitimate because `hbarrierHi` is quantified over
**all** graded Duhamel-from-`0` solutions with the datum, which is also what keeps it non-circular.

⚠ **The datum's budget is decoupled from the barrier**, and this is the one genuinely structural
item of the regrading (blueprint §3.3). `Limit.MomentData` asks for a plain `Sin : ℕ → ℝ`, and the
landed call sites passed the barrier itself into that slot — so barrier and datum budget were the
*same object*. Under `B : ℝ → ℕ → ℝ` that no longer typechecks, and partially applying `B` at a
fixed horizon would silently re-introduce the single horizon this gate exists to remove. They are
therefore separate: `D` carries the datum's own budget `Sin`, and `hSinB` bridges. At each member
the datum is re-budgeted from `Sin` to `B (n + 1)` — nothing but `Limit.EnvBound.mono` on
`hinenv` and `hBorder` for `hinmono`, no definitional change to `Limit.MomentData`,
`Limit.momentBudget` or `Limit.gevRhsConst`.

⚠ **The barrier's `w` carries smooth velocity fibres, interval-integrability at every order, and an
a-priori graded envelope on the window** (GATE P20-C branches (C-i), graded form, 2026-08-28, and
(C-i′), graded form, 2026-08-29). As at order `0`, where they are supplied is worth naming, because
it is the site that makes the sharpening step legitimate rather than merely convenient: the member
`u` returned by `Limit.exists_duhamelHi_on_Icc` comes with its `Limit.RegIterHi` class, whose `hsm`
field is the first conjunct, whose membership feeds
`Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` for the second, and whose `henv` field
*is* the third — at the graded budget `Limit.momentBudget d hε q0 r (n + 1) C_W (B (n+1) 0 + 1) Sf0
(B (n+1))`, which the sharpening step then improves to `B n`. The first two are moreover *the very
same facts* the conclusion already exports as the family's third and fourth clauses, so the
strengthened hypothesis costs this theorem one `have`
(`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness-graded`).

Interval and regime: every horizon `n : ℕ`; every `d`, every `0 < ε`, every `0 ≤ q0`, every `W` with
`C_W > 0`, `γ ≥ 1`, every `β` with **no truncation**, every datum inside its own budget `Sin`, which
`hSinB` places inside the barrier at every nonnegative horizon.

Faithfulness: weaker: the a-priori bound of `prop:P00-continuation` is a hypothesis (`hbarrierHi`,
the bi-graded restatement of `MATH-P20-apriori-barrier`) rather than a theorem. **Not**
restricted to `α = 0` and **not** truncated in `β` — genuinely every multi-index, matching
`Limit.RegIterHi` itself. -/
theorem exists_family_regProfileHiSolution {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ}
    {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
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
        ∧ ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf (c n) s β k η)
              (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t := by
  have key : ∀ n : ℕ, ∃ u : ℝ → MixedCoeffField d d,
      (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
          EnvBound q0 (B (n : ℝ) (∑ i, β i)) (momentOf u t β))
        ∧ (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
            ContDiff ℝ ∞ (fun ζ : X d => u t k (xToEuclidean ζ)))
        ∧ (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            IntervalIntegrable
              (fun s => regProfileRhs ε W f0 s (momentOf u s) β k η) volume 0 t)
        ∧ (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            momentOf u t β k η
              = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf u s) β k η)
        ∧ ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf u s β k η)
              (regProfileRhs ε W f0 t (momentOf u t) β k η) t := by
    intro n
    -- the absolute horizon of the local theory at this member
    have hTnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    -- the datum, re-budgeted from its OWN budget `Sin` to the barrier at that horizon
    have Dn : MomentData d q0 Sf0 (B ((n : ℝ) + 1)) f0 f_in :=
      ⟨D.hf0vel, D.hf0sm, D.hf0env, D.hf0mono, D.hinvel, D.hinsm,
        fun α => (D.hinenv α).mono (hSinB ((n : ℝ) + 1) (∑ j, α j) hTnn), hBorder _⟩
    obtain ⟨r, hr0, hr1, hstepHi⟩ :=
      exists_stepFamilyHi (T := (n : ℝ) + 1) hε hq0 hCW hgam hW Dn
    -- the bi-graded barrier, coarsened to the ONE order-graded constant the induction runs at
    have hbarT : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ (n : ℝ) + 1 →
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
          EnvBound q0 (B ((n : ℝ) + 1) (∑ i, β i)) (momentOf w t β) :=
      fun σ w hσ hσT hwsm hwint hwenv hd t ht β =>
        (hbarrierHi σ w hσ hwsm hwint hwenv hd t ht β).mono (hBhorizon (∑ i, β i) hσT)
    obtain ⟨u, hclass, _henv, hduh⟩ :=
      exists_duhamelHi_on_Icc hε hq0 hr0 Dn.hinvel Dn.hinsm Dn.hinenv hstepHi hbarT (n : ℝ)
        (Nat.cast_nonneg n) (by linarith)
    -- the two regularity conjuncts GATE P20-C branch (C-i) adds, from the member's own class
    have husm : ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun ζ : X d => u t k (xToEuclidean ζ)) :=
      fun t ht k => hclass.hsm t (by rw [window_zero]; exact ht) k
    have huint : ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s => regProfileRhs ε W f0 s (momentOf u s) β k η) volume 0 t :=
      fun t ht β k η => RegIterHi.intervalIntegrable_regProfileRhs_momentOf hε hq0
        (Nat.cast_nonneg n) W hclass D.hf0contAll β k η (by rw [window_zero]; exact ht)
    -- the a-priori graded envelope GATE P20-C branch (C-i′) adds, from the member's own class
    have huenv : ∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
        EnvBound q0 (S (∑ i, β i)) (momentOf u t β) :=
      ⟨momentBudget d hε q0 r ((n : ℝ) + 1) C_W (B ((n : ℝ) + 1) 0 + 1) Sf0 (B ((n : ℝ) + 1)),
        fun t ht β => hclass.henv t (by rw [window_zero]; exact ht) β⟩
    -- sharpen the member's envelope from `B (n + 1)` back to `B n`, by the barrier itself
    refine ⟨u, hbarrierHi (n : ℝ) u (Nat.cast_nonneg n) husm huint huenv hduh, husm, huint, hduh,
      ?_⟩
    intro t ht β k η
    exact momentOf_hasDerivAt_of_duhamelHi hε hq0 (Nat.cast_nonneg n) W D.hf0contAll hclass
      hduh ht β k η
  choose c henv hsm hint hduh heqn using key
  refine ⟨c, ?_, henv, hsm, hint, hduh, heqn⟩
  intro n β
  funext k η
  have h0 : (0 : ℝ) ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
    ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩
  have h := hduh n 0 h0 β k η
  rwa [intervalIntegral.integral_same, add_zero] at h

/-! ## Item Cg10 — coherence of the graded family, from order-`0` coherence alone -/

/-- **Coherence of every moment, for free.** `Limit.momentOf (c n) t β` reads the field `c n` only
through its value at `t`, so an equality of *fields* `c m t = c n t` — which is exactly what
order-`0` coherence (`Limit.glue_coherent_of_unique`) delivers — transports to every moment
simultaneously, by one `Limit.momentOf_apply` rewrite.

**No graded uniqueness theory is needed**, and in particular no graded analogue of
`Limit.duhamel_unique_long`: coherence of the order-`0` field *is* coherence of all of its moments.
This is the strongest instance in this packet of the "a moment is a functional of the field's value
at one time" principle.

Faithfulness: exact (helper). -/
theorem momentOf_coherent_of_unique {c : ℕ → ℝ → MixedCoeffField d d}
    (hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η)
    (m n : ℕ) (t : ℝ) (htm : |t| ≤ (m : ℝ)) (htn : |t| ≤ (n : ℝ)) (β : Fin d → ℕ)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    momentOf (c m) t β k η = momentOf (c n) t β k η := by
  have h : c m t = c n t := by
    funext k' η'
    exact hcoh m n t htm htn k' η'
  rw [momentOf_apply, momentOf_apply, h]

/-! ## Item Cg11 — the graded glued field solves the graded equation -/

/-- **The graded assembly half.** A coherent graded family of solutions on `[−n, n]` glues to a
single field on all of `ℝ` that

* pins the datum at `t = 0` at every order;
* carries the graded barrier at every time and every order;
* has smooth velocity fibres at every time;
* satisfies `eq:reg-profile` at **every** `β`, as a genuine two-sided derivative, at every `t : ℝ`.

Identical in shape to order `0`'s `Limit.glue_solves`. The derivative is obtained by
`HasDerivAt.congr_of_eventuallyEq`: near `t` the glue coincides with the member at horizon
`⌈|t|⌉₊ + 1`, whose *open* interval of validity contains a neighbourhood of `t`; taking one more
than the ceiling is what buys the strict inequality. Every transport from the member to the glue is
`Limit.glue_eq_of_le` followed by the one-line `Limit.momentOf_apply` rewrite, generic in `β`.

⚠ **The envelope is BI-graded, and this paragraph records a correction that has itself been
corrected.** Cg11 as printed in the P20b blueprint concluded `EnvBound q0 (Bh (glueIndex t))`,
transcribing order `0`'s horizon-indexed envelope `Sn : ℕ → ℝ`, and the landed declaration replaced
it by the order-indexed `EnvBound q0 (Bh (∑ i, β i))` on the grounds that *"that is the one
`prop:P00-continuation` needs"*. **GATE P20-A falsified that last clause, and the repair landed here
on 2026-08-28**: the label needs *both* gradings. The order grading was right and is not undone; the
horizon grading was dropped as redundant and it is not redundant, because
`eq:P00-continuation`'s constant grows with the horizon. So `Bh : ℝ → ℕ → ℝ`, the hypothesis `henv`
reads `Bh (n : ℝ) (∑ i, β i)` at member `n`, and the conclusion is
`EnvBound q0 (Bh (glueIndex t : ℝ) (∑ i, β i))` — the barrier at the least integer horizon covering
`t` and at the total velocity-moment order (`MATH-P20-apriori-barrier`,
`DEC-P20-barrier-horizon-uniform`). `Bh |t|` is not available, for order `0`'s reason: the family's
member is only known to obey the barrier at its own integer horizon.

Faithfulness: exact, at every `β` (order `0`'s `Limit.glue_solves` is `α = 0` only by construction,
not by a narrowing — this is the same theorem, one grade up). -/
theorem momentOf_glue_solves {ε q0 : ℝ} {W : LatticeVec d → ℂ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} {Bh : ℝ → ℕ → ℝ}
    {c : ℕ → ℝ → MixedCoeffField d d}
    (hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η)
    (hzero : ∀ (n : ℕ) (β : Fin d → ℕ), momentOf (c n) 0 β = f_in β)
    (henv : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ,
      EnvBound q0 (Bh (n : ℝ) (∑ i, β i)) (momentOf (c n) t β))
    (hsm : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => c n t k (xToEuclidean ζ)))
    (heqn : ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun s => momentOf (c n) s β k η)
        (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t) :
    (∀ β : Fin d → ℕ, momentOf (glue c) 0 β = f_in β)
      ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
          EnvBound q0 (Bh (glueIndex t : ℝ) (∑ i, β i)) (momentOf (glue c) t β))
      ∧ (∀ (t : ℝ) (k : LatticeVec d),
          ContDiff ℝ ∞ (fun ζ : X d => glue c t k (xToEuclidean ζ)))
      ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          HasDerivAt (fun s => momentOf (glue c) s β k η)
            (regProfileRhs ε W f0 t (momentOf (glue c) t) β k η) t := by
  -- a moment reads its field at one time only, so a field equality transports every order
  have hMO : ∀ (a a' : ℝ → MixedCoeffField d d) (s : ℝ), a s = a' s →
      momentOf a s = momentOf a' s := by
    intro a a' s h
    funext γ m ξ
    simp only [momentOf_apply, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β
    rw [hMO (glue c) (c (glueIndex 0)) 0 (glue_apply c 0)]
    exact hzero _ β
  · intro t β
    rw [hMO (glue c) (c (glueIndex t)) t (glue_apply c t)]
    exact henv _ t (abs_le.mp (abs_le_glueIndex t)) β
  · intro t k
    rw [glue_apply]
    exact hsm _ t (abs_le.mp (abs_le_glueIndex t)) k
  · intro t β k η
    -- one past the ceiling, so that `t` is strictly interior to the member's interval
    set n : ℕ := glueIndex t + 1 with hn
    have hlt : |t| < (n : ℝ) := by
      have h1 : |t| ≤ (glueIndex t : ℝ) := abs_le_glueIndex t
      have h2 : ((glueIndex t : ℝ)) < (n : ℝ) := by
        rw [hn]
        push_cast
        linarith
      linarith
    -- the glue is a *member* of the family at every time, and coherence lifts to every order
    -- by `Limit.momentOf_coherent_of_unique` — no graded uniqueness theory enters
    have hglue : ∀ s : ℝ, |s| ≤ (n : ℝ) → momentOf (glue c) s = momentOf (c n) s := by
      intro s hs
      funext γ m ξ
      rw [hMO (glue c) (c (glueIndex s)) s (glue_apply c s)]
      exact momentOf_coherent_of_unique hcoh (glueIndex s) n s (abs_le_glueIndex s) hs γ m ξ
    have hopen : IsOpen {s : ℝ | |s| < (n : ℝ)} :=
      isOpen_lt continuous_abs continuous_const
    have hev : ∀ᶠ s in nhds t, momentOf (glue c) s β k η = momentOf (c n) s β k η := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hlt) ?_
      intro s hs
      rw [hglue s (le_of_lt hs)]
    have hbase : HasDerivAt (fun s => momentOf (c n) s β k η)
        (regProfileRhs ε W f0 t (momentOf (c n) t) β k η) t :=
      heqn n t (Set.mem_Ioo.mpr ⟨by linarith [abs_lt.mp hlt |>.1], (abs_lt.mp hlt).2⟩) β k η
    have hval : regProfileRhs ε W f0 t (momentOf (c n) t) β k η
        = regProfileRhs ε W f0 t (momentOf (glue c) t) β k η := by
      rw [hglue t (le_of_lt hlt)]
    rw [← hval]
    exact hbase.congr_of_eventuallyEq hev

/-! ## Item Cg12 — the graded global headline -/

/-- **Global existence for `eq:reg-profile` at *every* velocity moment, from the graded barrier
alone.**

Given a **bi-graded** a-priori barrier `B : ℝ → ℕ → ℝ` — monotone in the horizon and in the order —
on graded Duhamel-from-`0` solutions with the datum `f^in` that have smooth velocity fibres, an
interval-integrable graded right-hand side and *some* a-priori graded envelope on the window, there
is a **single** field on all of `ℝ` whose every
moment takes the datum at `t = 0`, obeys `EnvBound q0 (B (glueIndex t) (∑ β))` at time `t`, has
smooth velocity fibres, and satisfies `eq:reg-profile` at every `t : ℝ` as a genuine two-sided
derivative — at **every** multi-index `β`, with no truncation.

The proof is a composition: `Limit.exists_family_regProfileHiSolution` constructs the graded family;
order-`0` coherence comes from the landed `Limit.glue_coherent_of_unique_graded` fed by
`Limit.exists_stepFamily_all_radii` (this is the family's zeroth moment, which *is* an order-`0`
Duhamel family, and its envelope now moves with the horizon, which is exactly why the *graded*
order-`0` coherence lemma and the *all-radii* step family are the ones needed);
`Limit.momentOf_coherent_of_unique` lifts that coherence to every order for free; and
`Limit.momentOf_glue_solves` assembles.

⚠ **This is the graded twin of `Limit.exists_global_regProfileRhsZeroSolution_of_barrier`, and it
supersedes nothing.** The two carry the *same* single disclosed hypothesis; this one is not
restricted to `α = 0`.

⚠ **Restated twice on 2026-08-28, disclosed — this is the declaration the graded repair exists
for.** GATE P20-A branch (A-i): the landed `hbarrierHi` bound one order-graded `B : ℕ → ℝ`
**before** the horizon `σ`, asserting a single envelope ball valid on every finite window at once.
That is strictly stronger than `prop:P00-continuation`, whose constant grows with the horizon, and
the only discharge in the tree was `Limit.barrierHi_of_zero_potential` at `W = 0`. GATE P20-C branch
(C-i): the quantified `w` now additionally carries smooth velocity fibres and interval-integrability
of its graded right-hand side, without which the Duhamel identity does not mean what it says
(Lean's `∫ s in 0..t` is `0` on a non-integrable integrand).

⚠ **Restated a third time on 2026-08-29, GATE P20-C branch (C-i′), graded form.** The quantified `w`
now also carries an a-priori graded envelope on the window,
`∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)`, with `S` absent from the
conclusion — the graded mirror of the slot the order-`0` `hbarrier` gained the same day, and the
Lean transcription of the source's standing `f_ε ∈ C([0,T]; X_*)`. Three added conjuncts on a
hypothesis is a strict weakening of it; the horizon grading moves the conclusion, to the covering
horizon. All three are supplied for free wherever the barrier is applied — the third is
`Limit.RegIterHi.henv` verbatim — and `Limit.barrierHi_of_zero_potential` proves the new shape
without using any of them (`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`,
`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness-graded`).

⚠ **The datum's budget `Sin` and the barrier `B` are now separate objects.** The landed statement
passed the barrier into `Limit.MomentData`'s budget slot, so the two were literally the same
function; under `B : ℝ → ℕ → ℝ` they cannot be, and collapsing them by fixing a horizon would
undo the gate. `hSinB` is the bridge. See `Limit.exists_family_regProfileHiSolution`.

Interval and regime: all of `ℝ`; every `d`, every `0 < ε`, every `0 ≤ q0`, every `W` with
`C_W > 0`, `γ ≥ 1`, every `β` with no truncation. The datum lies inside its own budget `Sin`, which
`hSinB` places inside the barrier at every nonnegative horizon.

Faithfulness: weaker in exactly one disclosed way — `hbarrierHi`, the bi-graded restatement of
`MATH-P20-apriori-barrier`, is a hypothesis rather than a theorem, exactly as at order `0`. **Not**
restricted to `α = 0` and **not** truncated in `β`; the graded exhausting family is **not**
hypothesized but constructed. -/
theorem exists_global_regProfileHiSolution_of_barrier {ε q0 C_W gamma : ℝ} {Sf0 Sin : ℕ → ℝ}
    {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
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
    ∃ C : ℝ → MixedCoeffField d d,
      (∀ β : Fin d → ℕ, momentOf C 0 β = f_in β)
        ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
            EnvBound q0 (B (glueIndex t : ℝ) (∑ i, β i)) (momentOf C t β))
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ)))
        ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf C s β k η)
              (regProfileRhs ε W f0 t (momentOf C t) β k η) t := by
  obtain ⟨c, hzero, henv, hsm, hint, hduh, heqn⟩ :=
    exists_family_regProfileHiSolution hε hq0 hCW hgam W hW D hBorder hBhorizon hSinB hbarrierHi
  -- the graded family's **zeroth** moment is literally an order-`0` Duhamel family, so order-`0`
  -- coherence applies to it verbatim
  have hfun : ∀ (n : ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (fun s => regProfileRhs ε W f0 s (momentOf (c n) s) 0 k η)
        = fun s => regProfileRhsZero ε W f0 s (c n s) k η := by
    intro n k η
    funext s
    rw [regProfileRhs_zero_eq, momentOf_zero]
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := MomentData.sum_zero_multiIndex d
  have hbar0 : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ) 0) (c n t) := by
    intro n t ht
    have h := henv n t ht 0
    rwa [hsum0, momentOf_zero] at h
  have hcont0 : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
      Continuous (c n t k) := fun n t ht k => continuous_of_contDiff_chart (hsm n t ht k)
  have hint0 : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t := by
    intro n t ht k η
    have h := hint n t ht 0 k η
    rwa [hfun n k η] at h
  have hduh0 : ∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      c n t k η = f_in 0 k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η := by
    intro n t ht k η
    have h := hduh n t ht 0 k η
    rwa [momentOf_zero, hfun n k η] at h
  -- the family's zeroth-moment envelope now moves with the horizon, so order-`0` coherence is the
  -- GRADED lemma at `fun σ => B σ 0`, fed by the step family uniform in the datum radius
  have hB0nn : ∀ i : ℕ, (0 : ℝ) ≤ B (i : ℝ) 0 := fun i =>
    (hbar0 i 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg i), Nat.cast_nonneg i⟩).nonneg
  have hcoh : ∀ (m n : ℕ) (t : ℝ), |t| ≤ (m : ℝ) → |t| ≤ (n : ℝ) →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c m t k η = c n t k η :=
    fun m n t htm htn k η =>
      glue_coherent_of_unique_graded (B := fun σ : ℝ => B σ 0) (hBhorizon 0)
        (fun i T => exists_stepFamily_all_radii hε hq0 hCW hgam W hW D.hf0envZero
          (D.sf0_nonneg 0) D.hf0cont (B (i : ℝ) 0) T (hB0nn i))
        hbar0 hcont0 hint0 hduh0 m n t htm htn k η
  obtain ⟨g0, genv, gsm, geqn⟩ := momentOf_glue_solves (Bh := B) hcoh hzero henv hsm heqn
  exact ⟨glue c, g0, genv, gsm, geqn⟩

/-! ## Item Cg13 — the graded barrier, and the headline's bundle, are not vacuous

`run_acceleration.md` §7 and §8.4: an abstract hypothesis bundle is worth exactly its inhabitants,
and the check to run first is at the most degenerate parameter. Order `0` runs it at the **zero
potential** `W = 0` (`Limit.regProfileRhsZero_zero_potential`, `Limit.barrier_of_zero_potential`,
`Limit.exists_global_regProfileRhsZeroSolution_of_barrier_nonvacuous`); the three declarations below
are the graded analogues, and `W = 0` is chosen for the same reason — it leaves the datum and the
equilibrium completely free. -/

/-- **At zero potential the graded vector field vanishes identically, at every multi-index.**

Both terms of `Limit.regProfileRhs` are built from `FieldTrace.shearDot` applied to
`FieldTrace.fieldCoeff ε W (b 0) t`, whose `Ŵ(ℓ)` factor is the only place `W` enters, so at `W = 0`
every summand of the mode sum vanishes. The graded second term additionally passes through
`Limit.sepsMoment`, a finite `Finset.Iic β` sum each of whose summands carries that same vanishing
factor — so no per-order argument is needed beyond `Finset.sum_eq_zero`.

Faithfulness: exact (a degeneracy statement; no source label). -/
theorem regProfileRhs_zero_potential {ε : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (t : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    regProfileRhs ε (0 : LatticeVec d → ℂ) f0 t b β k η = 0 := by
  have hfc : ∀ (cf : MixedCoeffField d d) (l : LatticeVec d) (jj : Fin d),
      fieldCoeff ε (0 : LatticeVec d → ℂ) cf t l jj = 0 := by
    intro cf l jj
    rw [fieldCoeff_apply]
    simp
  -- every mode sum against the zero field's trace vanishes termwise
  have hzs : ∀ (u : Fin d → MixedCoeffField d d) (m : LatticeVec d)
      (ξ : EuclideanSpace ℝ (Fin d)),
      (∑' l : LatticeVec d, ∑ jj : Fin d,
        fieldCoeff ε (0 : LatticeVec d → ℂ) (b 0) t l jj
          * u jj (m - l) (ξ - t • latticeToEuclidean l)) = 0 := by
    intro u m ξ
    have hterm : ∀ l : LatticeVec d, (∑ jj : Fin d,
        fieldCoeff ε (0 : LatticeVec d → ℂ) (b 0) t l jj
          * u jj (m - l) (ξ - t • latticeToEuclidean l)) = 0 :=
      fun l => Finset.sum_eq_zero fun jj _ => by rw [hfc, zero_mul]
    rw [tsum_congr hterm, tsum_zero]
  -- the quadratic term is a finite `Finset.Iic β` sum of such mode sums
  have h2 : regQuadMoment ε (0 : LatticeVec d → ℂ) t b β k η = 0 := by
    simp only [regQuadMoment, sepsMoment]
    refine Finset.sum_eq_zero fun γ _ => ?_
    have hz : shearDot t (fieldCoeff ε (0 : LatticeVec d → ℂ) (b 0) t)
        (dtMoment t (sepsMoment ε b) (β - γ)) k η = 0 := by
      rw [shearDot_apply]
      exact hzs _ k η
    rw [hz, mul_zero]
  rw [regProfileRhs_apply, regBg_apply, hzs, h2]
  ring

/-- **The graded a-priori barrier holds outright at zero potential**, at *every* datum, *every*
equilibrium and *every* bi-graded `B : ℝ → ℕ → ℝ` dominating the datum at horizon `0` and monotone
in the horizon: the graded Duhamel identity then reads `momentOf w t β = f^in_β` on the whole
interval, so the datum's own graded envelope `B 0` is the barrier, and horizon monotonicity raises
it to the horizon's value `B σ`.

The horizon grading is free here — the equation degenerates to `∂_t a_β = 0` regardless of it —
which is exactly why this witness says nothing about whether a *nonzero* potential admits a
horizon-uniform barrier; it does not (GATE P20-A, `MATH-P20-apriori-barrier`).

The two regularity conjuncts GATE P20-C branch (C-i) adds to `hbarrierHi`, and the a-priori graded
envelope branch (C-i′) adds, are equally free here and are simply **not used**: at `W = 0` every
moment of `w` is the datum's own, whose fibres are smooth because the datum's are, whose graded
envelope is the datum's own `B 0`, and whose graded integrand is identically `0`
(`Limit.regProfileRhs_zero_potential`), hence interval-integrable on every window at every order.
The witness therefore establishes the *stronger* hypothesis shape without paying anything for it —
the "at no cost" claim of the gate, checked at the one graded site that has to construct a barrier
rather than consume one (`DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-barrier-local-boundedness-graded`).

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem barrierHi_of_zero_potential {ε q0 : ℝ} {B : ℝ → ℕ → ℝ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hBhorizon : ∀ n : ℕ, Monotone (fun σ : ℝ => B σ n))
    (hin : ∀ α : Fin d → ℕ, EnvBound q0 (B 0 (∑ i, α i)) (f_in α)) :
    ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun ζ : X d => w t k (xToEuclidean ζ))) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s => regProfileRhs ε (0 : LatticeVec d → ℂ) f0 s (momentOf w s) β k η)
          volume 0 t) →
      (∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (S (∑ i, β i)) (momentOf w t β)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        momentOf w t β k η = f_in β k η
          + ∫ s in (0 : ℝ)..t,
              regProfileRhs ε (0 : LatticeVec d → ℂ) f0 s (momentOf w s) β k η) →
      ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (B σ (∑ i, β i)) (momentOf w t β) := by
  intro σ w hσ _hwsm _hwint _hwenv hduh t ht β
  have hval : momentOf w t β = f_in β := by
    funext k η
    rw [hduh t ht β k η]
    have hzero : (∫ s in (0 : ℝ)..t,
        regProfileRhs ε (0 : LatticeVec d → ℂ) f0 s (momentOf w s) β k η) = 0 := by
      have h : (fun s : ℝ =>
            regProfileRhs ε (0 : LatticeVec d → ℂ) f0 s (momentOf w s) β k η)
          = fun _ : ℝ => (0 : ℂ) := by
        funext s
        exact regProfileRhs_zero_potential s (momentOf w s) β k η
      rw [h, intervalIntegral.integral_zero]
    rw [hzero, add_zero]
  rw [hval]
  exact (hin β).mono (hBhorizon (∑ i, β i) hσ)

/-- **The graded headline's hypothesis bundle imposes no constraint on the datum or the
equilibrium.**

Taking `W = 0` satisfies `ass:P00-potential` for any `C_W > 0` and any `γ`, and makes the graded
barrier a theorem (`Limit.barrierHi_of_zero_potential`), so
`Limit.exists_global_regProfileHiSolution_of_barrier` applies with **no** constraint on `f^in` or on
`f⁰` beyond the graded standing data `Limit.MomentData` the construction runs on.

⚠ **What this does and does not show**, exactly as at order `0`. This is an implication, not a
witness: it shows the conjunction of hypotheses does not *force* the degenerate datum, by removing
the argument that could force it. It does not exhibit a concrete nonzero `f^in`/`f⁰` inhabiting
`Limit.MomentData` (any such pair is easy to build, e.g. from a Schwartz bump, but none is landed
here), and it does **not** exhibit an instance at a nonzero potential: at `W = 0` the graded
equation degenerates to `∂_t a_β = 0` at every `β`. A nondegenerate-potential instance needs the
graded barrier itself, which is `MATH-P20-apriori-barrier` one grade up.

The bi-grading of `B` is free in this witness — any `B` monotone in each slot with the datum inside
`B 0` serves, the constant one included — so it neither strengthens nor weakens the non-vacuity
claim. The datum reaches `B 0` through `hSinB`, the same bridge the headline uses; the witness is
therefore also the check that the decoupled `Sin`/`B` bundle is inhabited at all.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_global_regProfileHiSolution_of_barrier_nonvacuous {ε q0 C_W gamma : ℝ}
    {Sf0 Sin : ℕ → ℝ} {B : ℝ → ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hBorder : ∀ σ : ℝ, Monotone (B σ))
    (hBhorizon : ∀ n : ℕ, Monotone (fun σ : ℝ => B σ n))
    (hSinB : ∀ (σ : ℝ) (n : ℕ), 0 ≤ σ → Sin n ≤ B σ n) :
    ∃ C : ℝ → MixedCoeffField d d,
      (∀ β : Fin d → ℕ, momentOf C 0 β = f_in β)
        ∧ (∀ (t : ℝ) (β : Fin d → ℕ),
            EnvBound q0 (B (glueIndex t : ℝ) (∑ i, β i)) (momentOf C t β))
        ∧ (∀ (t : ℝ) (k : LatticeVec d),
            ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ)))
        ∧ ∀ (t : ℝ) (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => momentOf C s β k η)
              (regProfileRhs ε (0 : LatticeVec d → ℂ) f0 t (momentOf C t) β k η) t := by
  have hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖(0 : LatticeVec d → ℂ) k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)) := by
    intro k _
    have hrp : (0 : ℝ) ≤ latticeNorm k ^ (-(1 + gamma)) :=
      Real.rpow_nonneg (latticeNorm_nonneg k) _
    have h0 : ‖(0 : LatticeVec d → ℂ) k‖ = 0 := by simp
    rw [h0]
    exact mul_nonneg hCW.le hrp
  have hin0 : ∀ α : Fin d → ℕ, EnvBound q0 (B 0 (∑ i, α i)) (f_in α) :=
    fun α => (D.hinenv α).mono (hSinB 0 (∑ j, α j) le_rfl)
  exact exists_global_regProfileHiSolution_of_barrier (gamma := gamma) hε hq0 hCW hgam
    (0 : LatticeVec d → ℂ) hW D hBorder hBhorizon hSinB
    (barrierHi_of_zero_potential hBhorizon hin0)

end

end Limit

end LandauDamping
