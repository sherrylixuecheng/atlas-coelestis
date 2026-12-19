import LandauDamping.Limit.Existence.Extend

/-!
# P20a Part C, Layer J2 — the exhausting family, constructed

The half of `prop:P00-continuation` that P20's Layer H had to hypothesize. `Limit/Existence/
Glue.lean` assembles a coherent exhausting family of Duhamel solutions into one global field; this
file **produces** that family, from the a-priori barrier alone. That is exactly the trigger of
register entry `MATH-P20-basetime-picard`.

## The induction, and why it closes

`Limit.exists_duhamel_extend` (item C5) lengthens a solution by one step `r` at each end. Iterating
it by induction on `j : ℕ` reaches radius `j·r` (`Limit.exists_duhamel_radius`), and choosing
`j = ⌈ρ/r⌉₊` reaches any prescribed radius `ρ` (`Limit.exists_duhamel_on_Icc`).

Two things make the induction close, and both are decisions taken upstream:

* **The step length does not shrink.** `Limit.exists_picardSetup` produces, at each *absolute*
  horizon `T`, a single `r > 0` that works at **every** base time `t0` with `|t0| + r ≤ T` and at
  every datum inside the barrier. That uniformity is GATE P20a-A branch (A-i): the ball and
  contraction constants are evaluated at `T`, not at the base point, so they do not degrade as the
  base point moves outward. Under branch (A-ii) the step length would shrink with `|t0|` and the
  induction would stall at a finite radius — the classic maximal-interval failure.
* **The ball radius does not grow.** Each step lands in the ball of radius `B + 1`, and the barrier
  pulls it back to `B` before the next step starts (the second of `Limit.exists_duhamel_extend`'s
  two barrier applications). Without that the radii would be `B, B+1, B+2, …` and no fixed step
  family would serve.

At horizon `n : ℕ` the file runs the local theory at absolute horizon `T := n + 1`, which leaves
room for the last step: the solution is needed only out to radius `n`, and `n + r ≤ n + 1` because
`Limit.exists_picardSetup` returns `r ≤ 1`.

## What is still hypothesized

Exactly one thing: the **barrier**, in the shape GATE P20-A branch (A-i) regraded and GATE P20-C
branches (C-i)/(C-i′) qualified —

    B : ℝ → ℝ  monotone,
    ∀ σ ≥ 0, ∀ w, (w has continuous velocity fibres on [−σ, σ])
                → (w's right-hand side is interval-integrable from 0 on [−σ, σ])
                → (∃ S, w has envelope S on [−σ, σ])
                → (w solves Duhamel from 0 on [−σ, σ] with datum c_in)
                → ∀ t ∈ [−σ, σ], EnvBound q0 (B σ) (w t)

quantified over *all* such Duhamel solutions with the given datum, not over the constructed one,
which is what keeps it from being circular.

⚠ **And it is no longer only hypothesized: `Limit.barrier_regProfileRhsZero`
(`Limit/Existence/Barrier/Main.lean`) PROVES this exact shape**, at
`B σ = Limit.barrierConst d hε q0 σ C_W γ S_{f⁰} S_in N_in`, so
`Limit.exists_global_regProfileRhsZeroSolution_unconditional`
(`Limit/Existence/Barrier/Unconditional.lean`) is the barrier-free instance of the headline below.
`MATH-P20-apriori-barrier` remains open only for the **graded** (`Hi`) and Gevrey chains. The
exhausting family is **no longer** hypothesized either.

⚠ **The a-priori local envelope conjunct is the third and last repair to this landed statement**
(2026-08-29, `DEC-P20-barrier-local-boundedness`, GATE P20-C branch (C-i′)). GATE C(C-i)'s two
slots are pointwise in `(k, η)` and supply no modulus uniform in the frequency, so
`Limit.envSup q0 (w ·)` is lower semicontinuous but need not be locally finite: a bound on `[0, t]`
yields none on `[t, t + δ]` and no continuous induction closes. The conjunct
`∃ S, ∀ t ∈ [−σ, σ], EnvBound q0 S (w t)` — `S` existentially bound and **absent from the
conclusion** — is the Lean transcription of the source's standing `f_ε ∈ C([0,T]; X_*)`;
`prop:P00-continuation` is a *continuation criterion* for a solution already in the Banach space,
not an existence statement for an arbitrary function satisfying the integral identity. It is a
strict weakening of the hypothesis, hence a strict strengthening of every theorem below, and it is
free at all three call sites (`Limit.RegIterZero.henv` verbatim), exactly as C-i's own two were.

⚠ **The two regularity conjuncts are a repair to a landed statement** (2026-08-28,
`DEC-P20-barrier-regularity-hypotheses`, GATE P20-C branch (C-i)). The landed `hbarrier` quantified
over an arbitrary `w : ℝ → MixedCoeffField d d` with no measurability, continuity, integrability or
a-priori finiteness — only the pointwise Duhamel identity. That is not enough for any step of
`prop:P00-continuation`'s own argument (`mixedL2Norm (w t)` needs fibre measurability; the energy
identity needs differentiation under `Σ_k ∫ dη`), and it is not even enough to make the identity
mean what it says: Lean's `∫ s in 0..t` returns `0` on a non-integrable integrand, so a `w`
integrable at some `(k, η)` and not at others satisfies it with junk. Adding the two conjuncts is a
strict **weakening** of the hypothesis and hence a strict **strengthening** of every theorem below.
The blueprint claimed both were free at every call site; that has now been checked by doing it, and
it is true — every application here has a `Limit.RegIterZero` class in hand, whose `hfib` field is
the first conjunct and whose membership feeds `Limit.intervalIntegrable_regProfileRhsZero` for the
second, and `Limit.barrier_of_zero_potential` establishes the stronger shape without using either.

⚠ **The constant is graded by the horizon, and that is a repair to a landed statement**
(2026-08-28, `DEC-P20-barrier-horizon-uniform`). The landed shape bound one real `B` *before* `σ`,
i.e. one envelope ball serving every finite window. `prop:P00-continuation` does not prove that:
its constant grows with `T`, through the `(1 + T)^N` in `lem:P00-field-bound`'s own constant and
again through `∫_0^T b ≤ b̄T`. The horizon-uniform form was therefore strictly stronger than the
source, and the only discharge in the whole tree was `Limit.barrier_of_zero_potential` at `W = 0`.
The graded form is the faithful transcription. Nothing in the continuation argument resisted the
change: it is signature edits plus `Limit.EnvBound.mono` against `Monotone B`. The internal
lemmas `Limit.exists_duhamel_extend`/`_radius`/`_on_Icc` keep a single real `B` — the barrier's
value at their own absolute horizon `T` — and merely restrict their `hbarrier` to horizons
`σ ≤ T`.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `W` with `C_W > 0` and `γ ≥ 1`, every datum inside
the barrier. `Limit.exists_duhamel_radius` and `Limit.exists_duhamel_on_Icc` are stated at a fixed
absolute horizon `T` with the radius bounded by it; `Limit.exists_family_regProfileRhsZeroSolution`
and the headline quantify over all horizons.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## From the Duhamel identity to the equation

The fundamental theorem of calculus step, decoupled from `Limit.PicardSetup`. The landed
`Limit.picardLimitZero_hasDerivAt` proves this for the *constructed* Picard limit; the field the
continuation induction produces is a stitch of Picard limits, not a Picard limit, so the same
argument is needed one level up. -/

/-- **A Duhamel-from-`0` solution in the iterate class satisfies `eq:reg-profile` at `α = 0`** at
every *interior* time of its interval, as a genuine two-sided `HasDerivAt`.

`intervalIntegral.integral_hasDerivAt_right` applied to the Duhamel identity: the integrand is
interval-integrable (`Limit.intervalIntegrable_regProfileRhsZero`) and continuous at the endpoint
(`Limit.continuousOn_regProfileRhsZero_time`), both of which the class supplies. The `HasDerivAt`
is then transported back to the field itself by `HasDerivAt.congr_of_eventuallyEq`, the
`EventuallyEq` coming from the Duhamel identity on the **open** interval.

Interval and regime: the open interval `(−ρ, ρ)` with `0 ≤ ρ`; every `d`, every `0 < ε`, every
`0 ≤ q0`.

Faithfulness: exact — `Limit.RegProfileSolution.heqn` at `α = 0`, on `(−ρ, ρ)` instead of
`[0, ∞)`. -/
theorem hasDerivAt_of_duhamel {ε q0 S L ρ : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0) (hρ : 0 ≤ ρ)
    (W : LatticeVec d → ℂ) {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) {c_in : MixedCoeffField d d}
    {c : ℝ → MixedCoeffField d d} (hc : RegIterZero q0 S L 0 ρ c)
    (hduh : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c s) k η)
    {t : ℝ} (ht : t ∈ Set.Ioo (-ρ) ρ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => c s k η) (regProfileRhsZero ε W f0 t (c t) k η) t := by
  have htw : t ∈ Set.Icc (-ρ) ρ := Set.Ioo_subset_Icc_self ht
  have hcontOn : ContinuousOn (fun s => regProfileRhsZero ε W f0 s (c s) k η)
      (Set.Icc (0 - ρ) (0 + ρ)) := continuousOn_regProfileRhsZero_time hε hq0 W hc hf0cont k η
  rw [window_zero] at hcontOn
  have hIcc : Set.Icc (-ρ) ρ ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hIoo : Set.Ioo (-ρ) ρ ∈ nhds t := Ioo_mem_nhds ht.1 ht.2
  have hcontAt : ContinuousAt (fun s => regProfileRhsZero ε W f0 s (c s) k η) t :=
    hcontOn.continuousAt hIcc
  have hint : IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume 0 t :=
    intervalIntegrable_regProfileRhsZero hε hq0 hρ W hc hf0cont k η
      (by rw [window_zero]; exact htw)
  have hmeas : StronglyMeasurableAtFilter
      (fun s => regProfileRhsZero ε W f0 s (c s) k η) (nhds t) volume :=
    ⟨Set.Ioo (-ρ) ρ, hIoo,
      (hcontOn.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hadd := hFTC.const_add (c_in k η)
  refine hadd.congr_of_eventuallyEq ?_
  filter_upwards [hIoo] with s hs
  exact hduh s (Set.Ioo_subset_Icc_self hs) k η

/-! ## Item C6 — iterating the extension step to radius `j·r` -/

/-- **Every radius of the form `j·r` below the absolute horizon is reached**, by induction on the
number of steps `j : ℕ`.

Base case: the constant field `fun _ => c_in`. Its window is the single point `{0}`, where the
Duhamel identity is `intervalIntegral.integral_same` and the Lipschitz field is the trivial
`0 ≤ 0` — in particular the base case needs **no** sign information about the Lipschitz constant.

Step: `Limit.exists_duhamel_extend` at `ρ := j·r`, admissible because `(j + 1)·r ≤ T`.

⚠ The step length `r` and the ball radius `B + 1` are the **same** at every `j`. That is what makes
this an induction rather than a sequence of shrinking steps; see the module docstring.

Interval and regime: `0 ≤ r`, `(j : ℝ)·r ≤ T`; every `d`, every `0 < ε`, every `0 ≤ q0`. The class
constant is `Limit.rhsEnvConst d hε q0 T C_W Sf0 (B + 1)`, at the absolute horizon `T`.

⚠ **`hbarrier` is asked for only at horizons `σ ≤ T`** (GATE P20-A branch (A-i)). Every application
inside the induction is at `σ ∈ {j·r, (j+1)·r}`, all `≤ T`, so nothing is lost; the single real `B`
is the value at `T` of the horizon-graded barrier that
`Limit.exists_family_regProfileRhsZeroSolution` carries
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

⚠ **`hbarrier` additionally asks its `w` for continuous velocity fibres, an interval-integrable
right-hand side and an a-priori envelope bound on the window** (GATE P20-C branches (C-i) and
(C-i′)). This theorem consumes the hypothesis only by handing it to
`Limit.exists_duhamel_extend`, which supplies all three conjuncts from the class it already has
(`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness`).

Faithfulness: weaker: `α = 0` only (`DEC-P20-moment-construction`), and the a-priori bound of
`prop:P00-continuation` is a hypothesis (`hbarrier`) rather than a theorem
(`MATH-P20-apriori-barrier`). -/
theorem exists_duhamel_radius {ε q0 B Sf0 C_W gamma T r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hr : 0 ≤ r) {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) {c_in : MixedCoeffField d d}
    (hin : EnvBound q0 B c_in) (hincont : ∀ m : LatticeVec d, Continuous (c_in m))
    (hstep : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
      (∀ m : LatticeVec d, Continuous (u_in m)) →
        PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hbarrier : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ T →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 B (w t))
    (j : ℕ) (hjT : (j : ℝ) * r ≤ T) :
    ∃ u : ℝ → MixedCoeffField d d,
      RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) 0 ((j : ℝ) * r) u
        ∧ (∀ t ∈ Set.Icc (-((j : ℝ) * r)) ((j : ℝ) * r), EnvBound q0 B (u t))
        ∧ ∀ t ∈ Set.Icc (-((j : ℝ) * r)) ((j : ℝ) * r),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              u t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (u s) k η := by
  induction j with
  | zero =>
      refine ⟨fun _ => c_in, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro t _
        exact hin.mono (by linarith)
      · intro t ht t' ht'
        have h1 : t = 0 := le_antisymm (by simpa using ht.2) (by simpa using ht.1)
        have h2 : t' = 0 := le_antisymm (by simpa using ht'.2) (by simpa using ht'.1)
        subst h1
        subst h2
        intro k η
        have hz : ((fun _ : ℝ => c_in) 0 - (fun _ : ℝ => c_in) 0) k η = (0 : ℂ) := by
          simp
        rw [hz]
        simp
      · intro t _ k
        exact hincont k
      · intro t _
        exact hin
      · intro t ht k η
        have h1 : t = 0 := le_antisymm (by simpa using ht.2) (by simpa using ht.1)
        subst h1
        rw [intervalIntegral.integral_same, add_zero]
  | succ j ih =>
      have hexp : ((j : ℝ) + 1) * r = (j : ℝ) * r + r := by ring
      have hcast : ((j + 1 : ℕ) : ℝ) * r = (j : ℝ) * r + r := by
        push_cast
        ring
      rw [hcast] at hjT
      have hjr0 : (0 : ℝ) ≤ (j : ℝ) * r := mul_nonneg (Nat.cast_nonneg j) hr
      obtain ⟨u, hclass, henv, hduh⟩ := ih (by linarith)
      obtain ⟨v, _, hvclass, hvenv, hvduh⟩ :=
        exists_duhamel_extend hε hq0 hr hf0cont hstep hbarrier hjr0 hjT hclass hduh
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [hcast]
        exact hvclass
      · rw [hcast]
        exact hvenv
      · rw [hcast]
        exact hvduh

/-! ## Item C7 — every radius below the absolute horizon -/

/-- **Every radius `ρ` with `ρ + r ≤ T` is reached.** Take `j := ⌈ρ/r⌉₊` steps: then
`ρ ≤ j·r` (`Nat.le_ceil`) and `j·r < ρ + r ≤ T` (`Nat.ceil_lt_add_one`, at `r > 0`), so item C6
applies at `j` and the resulting solution is restricted from radius `j·r` down to `ρ` — one
`Set.Icc` inclusion, plus `Limit.RegIterZero.mono_radius` for the class.

Interval and regime: `0 < r`, `0 ≤ ρ`, `ρ + r ≤ T`; every `d`, every `0 < ε`, every `0 ≤ q0`.
`hbarrier` is asked for only at horizons `σ ≤ T`, and only for `w` with continuous velocity fibres,
an interval-integrable right-hand side and an a-priori envelope bound on the window, exactly as in
`Limit.exists_duhamel_radius` (`DEC-P20-barrier-horizon-uniform`,
`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness`).

Faithfulness: as `Limit.exists_duhamel_radius`. -/
theorem exists_duhamel_on_Icc {ε q0 B Sf0 C_W gamma T r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hr : 0 < r) {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) {c_in : MixedCoeffField d d}
    (hin : EnvBound q0 B c_in) (hincont : ∀ m : LatticeVec d, Continuous (c_in m))
    (hstep : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
      (∀ m : LatticeVec d, Continuous (u_in m)) →
        PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hbarrier : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ T →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 B (w t))
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hρT : ρ + r ≤ T) :
    ∃ u : ℝ → MixedCoeffField d d,
      RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) 0 ρ u
        ∧ (∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 B (u t))
        ∧ ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            u t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (u s) k η := by
  set j : ℕ := ⌈ρ / r⌉₊ with hj
  have hdiv0 : (0 : ℝ) ≤ ρ / r := div_nonneg hρ hr.le
  have hge : ρ ≤ (j : ℝ) * r := by
    have h := Nat.le_ceil (ρ / r)
    rw [hj]
    exact (div_le_iff₀ hr).mp h
  have hlt : (j : ℝ) * r < ρ + r := by
    have h : ((⌈ρ / r⌉₊ : ℕ) : ℝ) < ρ / r + 1 := Nat.ceil_lt_add_one hdiv0
    have hmul : ((⌈ρ / r⌉₊ : ℕ) : ℝ) * r < (ρ / r + 1) * r :=
      mul_lt_mul_of_pos_right h hr
    have hcan : (ρ / r + 1) * r = ρ + r := by
      field_simp
    rw [hj]
    linarith [hmul, hcan.le, hcan.ge]
  obtain ⟨u, hclass, henv, hduh⟩ :=
    exists_duhamel_radius hε hq0 hr.le hf0cont hin hincont hstep hbarrier j (by linarith)
  have hsub : Set.Icc (-ρ) ρ ⊆ Set.Icc (-((j : ℝ) * r)) ((j : ℝ) * r) :=
    Set.Icc_subset_Icc (by linarith) hge
  exact ⟨u, hclass.mono_radius hge, fun t ht => henv t (hsub ht),
    fun t ht => hduh t (hsub ht)⟩

/-! ## Item C8 — the exhausting family -/

/-- **The exhausting family, constructed.** For every `n : ℕ` there is a Duhamel-from-`0` solution
on `[−n, n]` taking the datum at `t = 0`, obeying the barrier, with continuous velocity fibres,
integrable integrand, and satisfying `eq:reg-profile` at `α = 0` on the open interval.

At each `n` the local theory is run at absolute horizon `T := n + 1`: `Limit.exists_picardSetup`
returns a step length `r ≤ 1` uniform in the base time, and `Limit.exists_duhamel_on_Icc` at
`ρ := n` applies because `n + r ≤ n + 1`. The family is then chosen with `choose`.

⚠ **The barrier is horizon-graded** (GATE P20-A branch (A-i), 2026-08-28): `B : ℝ → ℝ` monotone,
read at the horizon `σ`. This is the shape `prop:P00-continuation` actually proves — its constant
grows with the horizon — where the landed single real `B` was strictly stronger and dischargeable
nowhere but at `W = 0` (`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

**Where each value of `B` is read.** The continuation machinery at horizon `n` runs at the *one*
constant `B (n + 1)` — its absolute horizon — obtained from the graded barrier by
`Limit.EnvBound.mono` against `Monotone B`; that is why `Limit.exists_duhamel_extend`,
`Limit.exists_duhamel_radius` and `Limit.exists_duhamel_on_Icc` keep a single real `B` and merely
restrict their `hbarrier` to `σ ≤ T`. The family member's *stated* envelope is then sharpened back
to `B n` by one further application of the graded barrier to the solution just built — legitimate
because `hbarrier` is quantified over **all** Duhamel-from-`0` solutions with the datum, which is
also what keeps it non-circular. The datum is asked to lie inside `B 0`, the barrier at horizon
zero.

⚠ **The barrier's `w` carries fibre continuity, interval-integrability and an a-priori envelope
bound on the window** (GATE P20-C branches (C-i), 2026-08-28, and (C-i′), 2026-08-29). Where they
are supplied here is worth naming, because it is the site that makes the sharpening step legitimate
rather than merely convenient: the member `u` returned by `Limit.exists_duhamel_on_Icc` comes with
its `Limit.RegIterZero` class, whose `hfib` field is the first conjunct and whose membership feeds
`Limit.intervalIntegrable_regProfileRhsZero` for the second — and those are *the very same two
facts* the conclusion already exports as the family's third and fourth clauses. The third conjunct
is the member's *own* envelope bound at the coarser constant `B (n + 1)`, which
`Limit.exists_duhamel_on_Icc` already returns and which the sharpening step then improves to
`B n` — so the strengthened hypothesis costs this theorem nothing at all
(`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness`).

**This is exactly the hypothesis list of `Limit.exists_global_regProfileRhsZeroSolution`**, which
is why the headline below is a one-line composition. It is also the trigger of
`MATH-P20-basetime-picard`: the exhausting family is no longer hypothesized.

Interval and regime: every horizon `n : ℕ`; every `d`, every `0 < ε`, every `0 ≤ q0`, every `W`
with `C_W > 0`, `γ ≥ 1`, every datum inside the barrier.

Faithfulness: weaker: `α = 0` only (`DEC-P20-moment-construction`), and the a-priori bound of
`prop:P00-continuation` is a hypothesis (`hbarrier`) rather than a theorem
(`MATH-P20-apriori-barrier`). -/
theorem exists_family_regProfileRhsZeroSolution {ε q0 Sf0 C_W gamma : ℝ} {B : ℝ → ℝ} (hε : 0 < ε)
    (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    (hBmono : Monotone B) {c_in : MixedCoeffField d d} (hin : EnvBound q0 (B 0) c_in)
    (hincont : ∀ m : LatticeVec d, Continuous (c_in m))
    (hbarrier : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 (B σ) (w t)) :
    ∃ c : ℕ → ℝ → MixedCoeffField d d,
      (∀ n : ℕ, c n 0 = c_in)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ)) (c n t))
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d,
            Continuous (c n t k))
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c n s) k η) volume 0 t)
        ∧ (∀ n : ℕ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              c n t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c n s) k η)
        ∧ ∀ n : ℕ, ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun s => c n s k η) (regProfileRhsZero ε W f0 t (c n t) k η) t := by
  have hB0 : (0 : ℝ) ≤ B 0 := hin.nonneg
  have key : ∀ n : ℕ, ∃ u : ℝ → MixedCoeffField d d,
      (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 (B (n : ℝ)) (u t))
        ∧ (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d, Continuous (u t k))
        ∧ (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (u s) k η) volume 0 t)
        ∧ (∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              u t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (u s) k η)
        ∧ ∀ t ∈ Set.Ioo (-(n : ℝ)) (n : ℝ),
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
              HasDerivAt (fun s => u s k η) (regProfileRhsZero ε W f0 t (u t) k η) t := by
    intro n
    -- the absolute horizon of the local theory at this member, and the barrier's value there
    have hTnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hBT : (0 : ℝ) ≤ B ((n : ℝ) + 1) := le_trans hB0 (hBmono hTnn)
    have hinT : EnvBound q0 (B ((n : ℝ) + 1)) c_in := hin.mono (hBmono hTnn)
    -- the graded barrier, coarsened to the single constant the extension induction runs at
    have hbarT : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ (n : ℝ) + 1 →
        (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
        (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
        (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
        (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
        ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 (B ((n : ℝ) + 1)) (w t) :=
      fun σ w hσ hσT hwc hwi hwe hd t ht => (hbarrier σ w hσ hwc hwi hwe hd t ht).mono (hBmono hσT)
    obtain ⟨r, hr0, hr1, hfam⟩ :=
      exists_picardSetup (T := (n : ℝ) + 1) hε hq0 hCW hgam W hW hf0 hSf0 hf0cont hBT
    obtain ⟨u, hclass, henvu, hduh⟩ :=
      exists_duhamel_on_Icc hε hq0 hr0 hf0cont hinT hincont hfam hbarT (n : ℝ)
        (Nat.cast_nonneg n) (by linarith)
    -- the two regularity conjuncts GATE P20-C branch (C-i) adds, from the member's own class
    have hucont : ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), ∀ k : LatticeVec d, Continuous (u t k) :=
      fun t ht k => hclass.hfib t (by rw [window_zero]; exact ht) k
    have huint : ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ),
        ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (u s) k η) volume 0 t :=
      fun t ht k η =>
        intervalIntegrable_regProfileRhsZero hε hq0 (Nat.cast_nonneg n) W hclass hf0cont k η
          (by rw [window_zero]; exact ht)
    -- the a-priori local envelope bound GATE P20-C branch (C-i′) adds: the member's own bound at
    -- the coarser constant `B (n + 1)`, which the sharpening step then improves to `B n`
    have huenv : ∃ S : ℝ, ∀ t ∈ Set.Icc (-(n : ℝ)) (n : ℝ), EnvBound q0 S (u t) :=
      ⟨B ((n : ℝ) + 1), henvu⟩
    -- sharpen the member's envelope from `B (n + 1)` back to `B n`, by the graded barrier itself
    refine ⟨u, hbarrier (n : ℝ) u (Nat.cast_nonneg n) hucont huint huenv hduh, hucont, huint,
      hduh, ?_⟩
    · intro t ht k η
      exact hasDerivAt_of_duhamel hε hq0 (Nat.cast_nonneg n) W hf0cont hclass hduh ht k η
  choose c henv hcont hint hduh heqn using key
  refine ⟨c, ?_, henv, hcont, hint, hduh, heqn⟩
  intro n
  funext k η
  have h0 : (0 : ℝ) ∈ Set.Icc (-(n : ℝ)) (n : ℝ) :=
    ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩
  have h := hduh n 0 h0 k η
  rwa [intervalIntegral.integral_same, add_zero] at h

/-! ## Item C9 — the headline -/

/-- **Global existence for `eq:reg-profile` at `α = 0`, from the barrier alone.**

Given a **horizon-graded** a-priori barrier `B : ℝ → ℝ` — monotone, with
`EnvBound q0 (B σ) (w t)` for every Duhamel-from-`0` solution `w` with the datum `c_in` on
`[−σ, σ]` that has continuous velocity fibres, an interval-integrable right-hand side and *some*
envelope bound on the window — there is
a **single** field on all of `ℝ` that takes the datum at `t = 0`, obeys
`EnvBound q0 (B (glueIndex t))` at time `t`, has continuous velocity fibres, and satisfies
`eq:reg-profile` at `α = 0` at every `t : ℝ` as a genuine two-sided derivative.

The proof is a composition: `Limit.exists_family_regProfileRhsZeroSolution` constructs the
exhausting family, `Limit.exists_stepFamily_all_radii` supplies the local-existence step family
uniform in the base time and in the datum radius, and
`Limit.exists_global_regProfileRhsZeroSolution` assembles them (deriving coherence internally from
`Limit.duhamel_unique_long`).

⚠ **Restated (GATE P20-A branch (A-i), 2026-08-28), disclosed — this is the declaration the repair
exists for.** The landed statement bound one real `B` **before** the horizon `σ`, so its
`hbarrier` asserted a single envelope ball valid on every finite window at once. That is strictly
stronger than `prop:P00-continuation`, whose constant grows with the horizon (through the `(1+T)^N`
of `lem:P00-field-bound` and again through `∫_0^T b ≤ b̄T`), and the only discharge anywhere in the
tree was at `W = 0`. Grading `B` by the horizon makes the hypothesis exactly what the source
proves; the price is that the conclusion is graded too, which `run_acceleration.md`'s
`Ghat`-migration precedent (`Gevrey/ClosureGlobalHi.lean`) measured as free downstream.
See `MATH-P20-apriori-barrier` and `DEC-P20-barrier-horizon-uniform`.

⚠ **Strengthened again (GATE P20-C branch (C-i), 2026-08-28), disclosed.** `hbarrier`'s quantified
`w` now additionally carries fibre continuity and interval-integrability of its right-hand side.
The landed form asked for the envelope bound at an *arbitrary* `w` with no regularity at all, which
is more than `prop:P00-continuation` proves and, worse, is a hypothesis about fields for which the
Duhamel identity does not mean what it says (Lean's `∫ s in 0..t` is `0` on a non-integrable
integrand). Two added conjuncts on a hypothesis is a strict weakening of that hypothesis, so **this
theorem is strictly stronger than the landed one** — nothing in the conclusion moved. Both facts
are supplied for free wherever the barrier is applied, and `Limit.barrier_of_zero_potential` proves
the new shape without touching them (`DEC-P20-barrier-regularity-hypotheses`).

⚠ **Strengthened a third and final time (GATE P20-C branch (C-i′), 2026-08-29), disclosed — and
this is the refinement that makes `hbarrier` PROVABLE.** The quantified `w` now also carries
`∃ S, ∀ t ∈ [−σ, σ], EnvBound q0 S (w t)`: some a-priori envelope bound on the window, with `S`
absent from the conclusion. Without it the barrier is a statement about arbitrary functions
satisfying an integral identity, which `prop:P00-continuation` — a *continuation criterion* for a
solution already in `C([0,T]; X_*)` — does not prove and which no argument in the packet can
supply, since both C-i slots are pointwise in `(k, η)` and leave `Limit.envSup q0 (w ·)` possibly
infinite at every positive time. As with C-i, a further conjunct on a hypothesis strictly weakens
the hypothesis and strictly strengthens this theorem; nothing in the conclusion moved. **With it,
`Limit.barrier_regProfileRhsZero` fills this slot outright** and
`Limit.exists_global_regProfileRhsZeroSolution_unconditional` is the resulting barrier-free
theorem (`DEC-P20-barrier-local-boundedness`, `MATH-P20-apriori-barrier`).

⚠ **This theorem is the headline; `Limit.exists_global_regProfileRhsZeroSolution` is now the
assembly step it calls** (P20a blueprint item C10). The difference between the two is exactly the
exhausting family: hypothesized there, constructed here.

Interval and regime: all of `ℝ`; every `d`, every `0 < ε`, every `0 ≤ q0`, every `W` with
`C_W > 0`, `γ ≥ 1`. The datum lies inside `B 0`.

Faithfulness: weaker: `α = 0` only (`DEC-P20-moment-construction`), and the a-priori barrier of
`prop:P00-continuation` is a hypothesis rather than a theorem (`MATH-P20-apriori-barrier`). The
exhausting family is **no longer** hypothesized — it is constructed, which is what closes
`MATH-P20-basetime-picard`. -/
theorem exists_global_regProfileRhsZeroSolution_of_barrier {ε q0 Sf0 C_W gamma : ℝ} {B : ℝ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    (hBmono : Monotone B) {c_in : MixedCoeffField d d} (hin : EnvBound q0 (B 0) c_in)
    (hincont : ∀ m : LatticeVec d, Continuous (c_in m))
    (hbarrier : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 (B σ) (w t)) :
    ∃ C : ℝ → MixedCoeffField d d,
      C 0 = c_in
        ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ)) (C t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (C t k))
        ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => C s k η) (regProfileRhsZero ε W f0 t (C t) k η) t := by
  obtain ⟨c, hzero, hbar, hcont, hint, hduh, heqn⟩ :=
    exists_family_regProfileRhsZeroSolution hε hq0 hCW hgam W hW hf0 hSf0 hf0cont hBmono hin
      hincont hbarrier
  exact exists_global_regProfileRhsZeroSolution hBmono
    (exists_stepFamily_all_radii (gamma := gamma) hε hq0 hCW hgam W hW hf0 hSf0 hf0cont)
    hbar hzero hcont hint hduh heqn

/-! ## The headline's hypothesis bundle is inhabited

`run_acceleration.md` §7, and the specific lesson of `MATH-P20a-global-headline-vacuous`: for an
implication, "each hypothesis is individually satisfiable" is **not** the vacuity check — the check
is whether the *conjunction* is, and a family of hypotheses sharing a parameter is where that
distinction bites. The landed global headline failed exactly this test.

The witness below is the **zero potential** `W = 0`. It is chosen because it leaves the datum and
the equilibrium completely free, which is precisely where the landed bundle collapsed. -/

/-- **At zero potential the vector field vanishes identically.** Both halves of
`Limit.regProfileRhsZero` are built from `FieldTrace.fieldCoeff`, whose `Ŵ(ℓ)` factor is the only
place `W` enters; at `W = 0` every summand of both mode sums is `0`.

Faithfulness: exact (a degeneracy statement; no source label). -/
theorem regProfileRhsZero_zero_potential {ε : ℝ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (t : ℝ) (c : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    regProfileRhsZero ε (0 : LatticeVec d → ℂ) f0 t c k η = 0 := by
  have hfc : ∀ (l : LatticeVec d) (j : Fin d),
      fieldCoeff ε (0 : LatticeVec d → ℂ) c t l j = 0 := by
    intro l j
    rw [fieldCoeff_apply]
    simp
  rw [regProfileRhsZero_apply, regBg_apply, regQuad_apply]
  have h1 : (∑' l : LatticeVec d, ∑ j : Fin d,
      fieldCoeff ε (0 : LatticeVec d → ℂ) c t l j
        * gradVCoeff f0 0 j (k - l) (η - t • latticeToEuclidean l)) = 0 := by
    have hterm : ∀ l : LatticeVec d, (∑ j : Fin d,
        fieldCoeff ε (0 : LatticeVec d → ℂ) c t l j
          * gradVCoeff f0 0 j (k - l) (η - t • latticeToEuclidean l)) = 0 := by
      intro l
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hfc l j, zero_mul]
    rw [tsum_congr hterm, tsum_zero]
  have h2 : ((sepsSymbol ε k η : ℂ) * ∑' l : LatticeVec d,
      (∑ j : Fin d, fieldCoeff ε (0 : LatticeVec d → ℂ) c t l j * Nonlinear.dtSymbol t k η j)
        * ((sepsSymbol ε (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * c (k - l) (η - t • latticeToEuclidean l)) = 0 := by
    have hterm : ∀ l : LatticeVec d,
        (∑ j : Fin d, fieldCoeff ε (0 : LatticeVec d → ℂ) c t l j * Nonlinear.dtSymbol t k η j)
          * ((sepsSymbol ε (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
          * c (k - l) (η - t • latticeToEuclidean l) = 0 := by
      intro l
      have hz : (∑ j : Fin d,
          fieldCoeff ε (0 : LatticeVec d → ℂ) c t l j * Nonlinear.dtSymbol t k η j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hfc l j, zero_mul]
      rw [hz, zero_mul, zero_mul]
    rw [tsum_congr hterm, tsum_zero, mul_zero]
  rw [h1, h2]
  simp

/-- **The a-priori barrier holds outright at zero potential**, at *every* datum, *every*
equilibrium and *every* monotone grading `B`: the Duhamel identity then reads `w t = c_in` on the
whole interval, so the datum's own envelope `B 0` is the barrier, and monotonicity raises it to the
horizon's value `B σ`.

The grading is free here — the equation degenerates to `∂_t a = 0` regardless of it — which is
exactly why this witness says nothing about whether a *nonzero* potential admits a horizon-uniform
barrier; it does not (GATE P20-A, `MATH-P20-apriori-barrier`).

The three regularity conjuncts GATE P20-C branches (C-i) and (C-i′) add to `hbarrier` are equally
free here and are simply **not used**: at `W = 0` the field is the constant `c_in`, whose fibres
are continuous because the datum's are, whose envelope is the datum's own `B 0`, and whose Duhamel
integrand is identically `0` (`Limit.regProfileRhsZero_zero_potential`), hence interval-integrable
on every window. The witness therefore establishes the *stronger* hypothesis shape without paying
anything for it — which is the "at no cost" claim of the gate, checked at the one site that has to
construct a barrier rather than consume one (`DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-barrier-local-boundedness`).

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem barrier_of_zero_potential {ε q0 : ℝ} {B : ℝ → ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hBmono : Monotone B)
    {c_in : MixedCoeffField d d} (hin : EnvBound q0 (B 0) c_in) :
    ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s => regProfileRhsZero ε (0 : LatticeVec d → ℂ) f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η
          + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε (0 : LatticeVec d → ℂ) f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 (B σ) (w t) := by
  intro σ w hσ _hwcont _hwint _hwenv hduh t ht k η
  have hval : w t k η = c_in k η := by
    rw [hduh t ht k η]
    have hzero : (∫ s in (0 : ℝ)..t,
        regProfileRhsZero ε (0 : LatticeVec d → ℂ) f0 s (w s) k η) = 0 := by
      have : (fun s : ℝ => regProfileRhsZero ε (0 : LatticeVec d → ℂ) f0 s (w s) k η)
          = fun _ : ℝ => (0 : ℂ) := by
        funext s
        exact regProfileRhsZero_zero_potential s (w s) k η
      rw [this, intervalIntegral.integral_zero]
    rw [hzero, add_zero]
  rw [hval]
  exact (hin.mono (hBmono hσ)) k η

/-- **The headline's hypothesis bundle imposes no constraint on the datum or the equilibrium.**

Taking `W = 0` satisfies `ass:P00-potential` for any `C_W > 0` and any `γ` and makes the barrier a
theorem (`Limit.barrier_of_zero_potential`), so `Limit.exists_global_regProfileRhsZeroSolution_of_
barrier` applies with **no** constraint on `c_in` or on `f⁰`.

⚠ **What this does and does not show.** This is an implication, not a witness: it shows the
conjunction of hypotheses no longer *forces* `c_in = 0` and `f0 0 = 0` the way the landed bundle
did (`Limit.picardSetup_all_horizons_degenerate`), by removing the argument that forced it — it
does not exhibit a concrete nonzero `c_in`/`f0` discharging `EnvBound q0 (B 0) c_in` and
`EnvBound (q0+1) Sf0 (f0 0)` (any such pair is easy to construct, e.g. from a Schwartz bump, but
none is landed here). It does **not** exhibit an instance at a nonzero potential either; at
`W = 0` the equation degenerates to `∂_t a = 0`. A nondegenerate-potential instance needs the
barrier itself, which is `MATH-P20-apriori-barrier`.

The grading `B : ℝ → ℝ` is free in this witness — any monotone `B` with `EnvBound q0 (B 0) c_in`
serves, the constant one included — so it neither strengthens nor weakens the non-vacuity claim.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_global_regProfileRhsZeroSolution_of_barrier_nonvacuous {ε q0 Sf0 C_W gamma : ℝ}
    {B : ℝ → ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    (hBmono : Monotone B) {c_in : MixedCoeffField d d} (hin : EnvBound q0 (B 0) c_in)
    (hincont : ∀ m : LatticeVec d, Continuous (c_in m)) :
    ∃ C : ℝ → MixedCoeffField d d,
      C 0 = c_in
        ∧ (∀ t : ℝ, EnvBound q0 (B (glueIndex t : ℝ)) (C t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (C t k))
        ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => C s k η)
              (regProfileRhsZero ε (0 : LatticeVec d → ℂ) f0 t (C t) k η) t := by
  have hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖(0 : LatticeVec d → ℂ) k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)) := by
    intro k _
    have hrp : (0 : ℝ) ≤ latticeNorm k ^ (-(1 + gamma)) :=
      Real.rpow_nonneg (latticeNorm_nonneg k) _
    have : ‖(0 : LatticeVec d → ℂ) k‖ = 0 := by simp
    rw [this]
    exact mul_nonneg hCW.le hrp
  exact exists_global_regProfileRhsZeroSolution_of_barrier (gamma := gamma) hε hq0 hCW hgam
    (0 : LatticeVec d → ℂ) hW hf0 hSf0 hf0cont hBmono hin hincont
    (barrier_of_zero_potential hBmono hin)

end

end Limit

end LandauDamping
