import LandauDamping.Limit.Existence.Extend
import LandauDamping.Limit.Existence.MomentEqn

/-!
# P20b "Tier 2", File 1 — stitching two adjacent *graded* local solutions into one

The graded twin of `Limit/Existence/Extend.lean`. P20b Part A made the whole Picard surface
**graded** (`Limit.RegIterHi`, `Limit.PicardSetupHi`: every velocity-moment order `β : Fin d → ℕ`,
with no truncation) and **base-time general**; this file turns two graded local solutions, hung on
the ends of an existing one, into a **single** graded field on the longer interval that still
solves the Duhamel equation *from `0`* at every `β`.

## Nothing about the stitch itself is regraded

`Limit.stitch`, `Limit.stitch_eq_mid/left/right`, `Limit.stitch_mem_cases`,
`Limit.envBound_sub_trans`, `Limit.envBound_sub_symm` and `Limit.window_zero` are reused
**verbatim** from the order-`0` file. Two facts make that legitimate, and both are properties of
`Limit.momentOf` rather than of the stitch:

* `Limit.stitch` selects among three `ℝ → MixedCoeffField d d` by comparing `t` to `±ρ`; it never
  mentions a multi-index.
* `Limit.momentOf c t β` is a functional of the single value `c t` (`Limit/Existence/Moments.lean`),
  so an equality `stitch u wm wp ρ t = wm t` of *fields* transports to
  `momentOf (stitch u wm wp ρ) t β = momentOf wm t β` **for every `β` at once**, by
  `Limit.momentOf_apply` and nothing else. `Limit.RegIterHi`'s `hsm` and `henv` fields are per-time,
  so this single transport discharges both at every order with no case analysis beyond the
  order-`0` trichotomy.
* `Limit.envBound_sub_trans` and `Limit.envBound_sub_symm` are stated for arbitrary
  `x y z : MixedCoeffField d d`. Since `momentOf c t β` has that type at every `β`, the junction
  insertion algebra applies with **no** graded restatement — instantiated at
  `x := momentOf u t β` instead of `x := u t`.

## The three substantive facts

* `Limit.regIterHi_stitch` — the stitched field is still in the **graded** iterate class on
  `[−(ρ + r), ρ + r]`. As at order `0`, `hlip` is the only non-trivial field: for `t` and `t'` in
  different pieces the junction between them has to be inserted, and the constants add correctly
  only because `|t − j| + |j − t'| = |t − t'|` when `j` lies between them. The three pieces must
  share **one** graded Lipschitz function `L : ℕ → ℝ`, and they do: `Limit.PicardSetupHi.rhsBound`
  is `Limit.rhsMomentBound d hε q0 T C_W S0 Sf0 P.budget`, a pure function of
  `(d, ε, q0, r, T, C_W, S0, Sf0, Sin)` — **never of the base time `t0`** — so every piece produced
  by `Limit.exists_picardSetupHi` at one absolute horizon `T` carries the same one. That is GATE
  P20a-A branch (A-i)'s payoff, one grade up.
* `Limit.momentOf_duhamel_stitch` — the Duhamel identity **from `0`** holds for every moment of the
  stitched field on the whole longer interval. Three cases, exactly as at order `0`; the per-case
  integrand congruence is *cheaper* here than at order `0`, because the transport above is a
  `Limit.momentOf_apply` rewrite rather than an unfold-and-compute.
* `Limit.exists_duhamelHi_extend` — one step of the graded continuation induction, consuming the
  **graded** a-priori barrier twice, exactly where order `0` consumes the scalar one.

## The graded barrier, and where the ball radius went

Order `0` runs the induction inside a ball of radius `B + 1` and pulls back to `B`. The graded
analogue of the ball radius is not `B + 1` but the whole budget **function**
`Limit.momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B`, whose value at order `0` *is* `B 0 + 1`
(`Limit.PicardSetupHi.budget_zero`) and which grows with the order. That function, and the
Lipschitz function `Limit.rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0 (that budget)`, are what the
three pieces share; the barrier `hbarrierHi` pulls the stitched field's envelope back from the
budget down to `B` at every order **in one application**, not one per `β`.

`hstepHi` and `hbarrierHi` are flat hypotheses (GATE P20b-F's GATE 2), mirroring order-`0`'s own
`hstep`/`hbarrier`. The one hypothesis `hstepHi` carries that order `0` has no analogue for is
`IsVelocityMomentFamily g_in`: order `0`'s restart datum is a bare `MixedCoeffField d d` with no
naming-family structure to state, while the graded restart datum must *be* a naming family for
`Limit.MomentData.hinvel` to exist at all. It costs nothing —
`Limit.isVelocityMomentFamily_momentOf` holds unconditionally, at every field and every time.

⚠ **The quantified `w` now carries fibre smoothness and interval-integrability at every order
(GATE P20-C branch (C-i), applied to the graded chain 2026-08-28).** The landed `hbarrierHi`
quantified over an *arbitrary* `w : ℝ → MixedCoeffField d d` with no regularity whatsoever, only the
pointwise graded Duhamel identity — and Lean's `∫ s in 0..t` returns `0` on a non-integrable
integrand, so a `w` whose order-`β` right-hand side is integrable at some `(k, η)` and not at others
satisfies that identity with junk and was nonetheless asked to obey the graded envelope bound.
Adding the two conjuncts is a strict *weakening* of the hypothesis. The first is the graded class's
own `hsm` field — **smoothness of the velocity fibre, not mere continuity**, because that is what
`Limit.RegIterHi` carries and what every moment of `w` is defined through; the second is
interval-integrability at **every** `β`. Both are free at both applications below, from a
`Limit.RegIterHi` in hand: `hclass.hsm` at the first, `Limit.regIterHi_stitch`'s output at the
second, each feeding `Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf`
(`DEC-P20-barrier-regularity-hypotheses`).

⚠ **And it now carries an a-priori local envelope bound at every order (GATE P20-C branch (C-i′),
graded form, 2026-08-29).** The third conjunct is
`∃ S : ℕ → ℝ, ∀ t ∈ [−σ, σ], ∀ β, EnvBound q0 (S (∑ β)) (momentOf w t β)`, with `S` existentially
bound and **absent from the barrier's conclusion**: the graded transcription of the source's
standing `f_ε ∈ C([0,T]; X_*)`. It is order-graded because the envelope of a `β`-th moment is not
the envelope of the field — exactly as `hbarrierHi`'s own conclusion is — and it is the exact shape
of `Limit.RegIterHi.henv`, which is what fixes it. Order `0` measured that neither C-i conjunct
supplies it: both are pointwise in `(k, η)`, so `Limit.envSup q0 (w ·)` is lower semicontinuous and
may be `+∞` at every positive time, and the openness half of a continuous induction has no input.
It is free at both applications here for the same reason the other two are — the `Limit.RegIterHi`
in hand at each use has this as its `henv` field verbatim, at
`S := Limit.momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B`
(`DEC-P20-barrier-local-boundedness-graded`).

⚠ **The barrier hypothesis is now restricted to horizons `σ ≤ T` (GATE P20-A branch (A-i), graded
form).** The constant `B : ℕ → ℝ` of this file is still graded by the velocity-moment order
**only**, as before, but it no longer serves every horizon: it is the value at the **absolute**
horizon `T` of the bi-graded barrier `B : ℝ → ℕ → ℝ` that `Limit/Existence/ContinuationHi.lean`
carries, and the graded extension induction never looks past `T`. Restricting the quantifier is a
strict *weakening* of the hypothesis; what it buys is that the hypothesis is now derivable from the
bi-graded barrier by one `Limit.EnvBound.mono` against horizon monotonicity, which the
horizon-uniform form was not — `prop:P00-continuation`'s constant grows with the horizon
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

⚠ **`hf0cont` is now an explicit hypothesis of `Limit.exists_duhamelHi_extend`**, where it used to
be read off the wing setup's own `Limit.MomentData` (`Pp.hdata.hf0contAll`). GATE C forces this:
the *first* barrier application must now supply interval-integrability of the incoming solution's
graded right-hand side, and that fact needs the equilibrium's continuity at every multi-index —
whereas the wing setup that used to provide it can only be built *after* the first barrier
application has produced the junction datum's envelope. Order `0`'s `Limit.exists_duhamel_extend`
carries `hf0cont` for the same reason, so this is the faithful mirror; the sole call site
(`Limit.exists_duhamelHi_radius`) already has it for free from its own base-time-`0` setup.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every `β : Fin d → ℕ` with no truncation. The middle
interval is `[−ρ, ρ]` with `0 ≤ ρ`, each wing has elapsed radius `0 ≤ r`, and the extension step
additionally needs `ρ + r ≤ T` so that both wings' base points `±ρ` are admissible for the absolute
horizon `T`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`.
`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel` (`:1694`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The graded class shrinks freely in the window radius -/

/-- **The graded class shrinks freely in the window radius**, at a fixed base time — the three
fields are universally quantified over the window, and a smaller window is a subset. The graded
twin of `Limit.RegIterZero.mono_radius`.

⚠ As at order `0`, no `0 ≤ r'` is needed: `Set.Icc_subset_Icc` asks only `r' ≤ r`.

Faithfulness: exact (helper). -/
theorem RegIterHi.mono_radius {q0 t0 r r' : ℝ} {S L : ℕ → ℝ} {c : ℝ → MixedCoeffField d d}
    (h : RegIterHi q0 S L t0 r c) (hle : r' ≤ r) : RegIterHi q0 S L t0 r' c := by
  have hsub : Set.Icc (t0 - r') (t0 + r') ⊆ Set.Icc (t0 - r) (t0 + r) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨fun t ht => h.hsm t (hsub ht), fun t ht => h.henv t (hsub ht),
    fun t ht t' ht' => h.hlip t (hsub ht) t' (hsub ht')⟩

/-! ## Item Cg1 — splitting the graded Duhamel integral at an intermediate time -/

/-- **The graded Duhamel integral splits at any intermediate time.**
`∫_0^{t1} + ∫_{t1}^t = ∫_0^t` at the index-`β` integrand, which is what turns a *base-`t1`* graded
Duhamel identity into a base-`0` one once the moments at `t1` are known.

No interval membership is needed: `intervalIntegral.integral_add_adjacent_intervals` asks only for
integrability on the two pieces, and those are exactly what
`Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` supplies on any window.

Interval and regime: any `t1`, `t` for which the two integrability hypotheses hold; every `d`,
every `ε`, every `β`.

Faithfulness: exact (helper). -/
theorem regProfileRhs_integral_split {ε : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {a : ℝ → (Fin d → ℕ) → MixedCoeffField d d}
    {β : Fin d → ℕ} {t1 t : ℝ} (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h1 : IntervalIntegrable (fun s => regProfileRhs ε W f0 s (a s) β k η) volume 0 t1)
    (h2 : IntervalIntegrable (fun s => regProfileRhs ε W f0 s (a s) β k η) volume t1 t) :
    (∫ s in (0 : ℝ)..t1, regProfileRhs ε W f0 s (a s) β k η)
        + ∫ s in t1..t, regProfileRhs ε W f0 s (a s) β k η
      = ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (a s) β k η :=
  intervalIntegral.integral_add_adjacent_intervals h1 h2

/-! ## Item Cg2 — the stitched field is still in the graded iterate class -/

/-- **Graded class preservation across two junctions.** If the middle piece is in the graded class
on `[−ρ, ρ]`, each wing is in it on its own window with the **same** graded envelope `S : ℕ → ℝ` and
the **same** graded Lipschitz function `L : ℕ → ℝ`, and the wings match the middle piece at the
junctions, then the stitched field is in the graded class on `[−(ρ + r), ρ + r]`.

`hsm` and `henv` are per-time and per-order, and both follow from whichever piece the time lies in:
`Limit.stitch_mem_cases`, the three unfoldings of `Limit.stitch`, and — for `henv` — the fact that
`Limit.momentOf` reads its field at one time only, so a single field equality transports every
order at once.

**`hlip` is the substantive field**, at each fixed `β`. For `t ≤ t'` in different pieces the
junction between them is inserted by `Limit.envBound_sub_trans` (which is already generic over
`MixedCoeffField d d`, hence needs no graded restatement), and the constants add to the right thing
because

    |t − j| + |j − t'| = |t − t'|   whenever  t ≤ j ≤ t' .

A pair straddling both junctions needs both insertions, with the middle contribution
`L(∑ β_j)·|(−ρ) − ρ| = 2 L(∑ β_j) ρ`. The reduction to `t ≤ t'` is `Limit.envBound_sub_symm`
together with `abs_sub_comm`.

⚠ The three pieces must share **one** `L : ℕ → ℝ`. They do, because every piece produced at a
common absolute horizon `T` carries `L = Limit.PicardSetupHi.rhsBound`, which is a function of
`(d, ε, q0, r, T, C_W, S0, Sf0, Sin)` alone and does not move with the base time.

Interval and regime: `0 ≤ ρ`, `0 ≤ r`; every `d`, every `q0`, every `S`, every `L`, every `β`.

Faithfulness: exact (a class-preservation statement; no source label). -/
theorem regIterHi_stitch {q0 ρ r : ℝ} {S L : ℕ → ℝ} {u wm wp : ℝ → MixedCoeffField d d}
    (hu : RegIterHi q0 S L 0 ρ u) (hm : RegIterHi q0 S L (-ρ) r wm)
    (hp : RegIterHi q0 S L ρ r wp) (hmp : wp ρ = u ρ) (hmm : wm (-ρ) = u (-ρ))
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    RegIterHi q0 S L 0 (ρ + r) (stitch u wm wp ρ) := by
  -- `momentOf` reads its field at one time only, so a field equality transports every order
  have hMO : ∀ (c c' : ℝ → MixedCoeffField d d) (t : ℝ), c t = c' t →
      ∀ β : Fin d → ℕ, momentOf c t β = momentOf c' t β := by
    intro c c' t h β
    funext m ξ
    simp only [momentOf_apply, h]
  -- the three windows, in the spellings the case analysis produces
  have hMm : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), t ∈ Set.Icc (-ρ - r) (-ρ + r) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hMp : ∀ t ∈ Set.Icc ρ (ρ + r), t ∈ Set.Icc (ρ - r) (ρ + r) := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hMu : ∀ t ∈ Set.Icc (-ρ) ρ, t ∈ Set.Icc (0 - ρ) (0 + ρ) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the three pieces' values on their closed intervals
  have hvm : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), stitch u wm wp ρ t = wm t :=
    fun t ht => stitch_eq_left hρ hmm ht
  have hvu : ∀ t ∈ Set.Icc (-ρ) ρ, stitch u wm wp ρ t = u t :=
    fun t ht => stitch_eq_mid ht
  have hvp : ∀ t ∈ Set.Icc ρ (ρ + r), stitch u wm wp ρ t = wp t :=
    fun t ht => stitch_eq_right hρ hmp ht
  -- the same three, at every moment
  have hqm : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ β : Fin d → ℕ,
      momentOf (stitch u wm wp ρ) t β = momentOf wm t β :=
    fun t ht => hMO _ _ t (hvm t ht)
  have hqu : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ,
      momentOf (stitch u wm wp ρ) t β = momentOf u t β :=
    fun t ht => hMO _ _ t (hvu t ht)
  have hqp : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ β : Fin d → ℕ,
      momentOf (stitch u wm wp ρ) t β = momentOf wp t β :=
    fun t ht => hMO _ _ t (hvp t ht)
  -- the two junction matchings, at every moment
  have hqmm : ∀ β : Fin d → ℕ, momentOf wm (-ρ) β = momentOf u (-ρ) β := hMO _ _ (-ρ) hmm
  have hqmp : ∀ β : Fin d → ℕ, momentOf wp ρ β = momentOf u ρ β := hMO _ _ ρ hmp
  -- the three pieces' graded Lipschitz fields, on their closed intervals
  have hlm : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ t' ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ β : Fin d → ℕ,
      EnvBound q0 (L (∑ j, β j) * |t - t'|) (momentOf wm t β - momentOf wm t' β) :=
    fun t ht t' ht' β => hm.hlip t (hMm t ht) t' (hMm t' ht') β
  have hlp : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ t' ∈ Set.Icc ρ (ρ + r), ∀ β : Fin d → ℕ,
      EnvBound q0 (L (∑ j, β j) * |t - t'|) (momentOf wp t β - momentOf wp t' β) :=
    fun t ht t' ht' β => hp.hlip t (hMp t ht) t' (hMp t' ht') β
  have hlu : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ t' ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ,
      EnvBound q0 (L (∑ j, β j) * |t - t'|) (momentOf u t β - momentOf u t' β) :=
    fun t ht t' ht' β => hu.hlip t (hMu t ht) t' (hMu t' ht') β
  -- the junction memberships
  have hjm : (-ρ) ∈ Set.Icc (-(ρ + r)) (-ρ) := ⟨by linarith, le_refl _⟩
  have hjmu : (-ρ) ∈ Set.Icc (-ρ) ρ := ⟨le_refl _, by linarith⟩
  have hjp : ρ ∈ Set.Icc ρ (ρ + r) := ⟨le_refl _, by linarith⟩
  have hjpu : ρ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, le_refl _⟩
  -- the ordered half of `hlip`, at a fixed order
  have key : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ t' ∈ Set.Icc (-(ρ + r)) (ρ + r), t ≤ t' →
      ∀ β : Fin d → ℕ, EnvBound q0 (L (∑ j, β j) * |t - t'|)
        (momentOf (stitch u wm wp ρ) t β - momentOf (stitch u wm wp ρ) t' β) := by
    intro t ht t' ht' hle β
    rcases le_total t (-ρ) with hA | hA
    · -- `t` is in the left wing
      have htA : t ∈ Set.Icc (-(ρ + r)) (-ρ) := ⟨ht.1, hA⟩
      rcases le_total t' (-ρ) with hA' | hB'
      · -- both in the left wing
        rw [hqm t htA β, hqm t' ⟨ht'.1, hA'⟩ β]
        exact hlm t htA t' ⟨ht'.1, hA'⟩ β
      · rcases le_total t' ρ with hB'' | hC'
        · -- left wing to middle: one junction, at `−ρ`
          have htB : t' ∈ Set.Icc (-ρ) ρ := ⟨hB', hB''⟩
          rw [hqm t htA β, hqu t' htB β]
          have h1 : EnvBound q0 (L (∑ j, β j) * |t - (-ρ)|)
              (momentOf wm t β - momentOf wm (-ρ) β) := hlm t htA (-ρ) hjm β
          rw [hqmm β] at h1
          have h2 : EnvBound q0 (L (∑ j, β j) * |(-ρ) - t'|)
              (momentOf u (-ρ) β - momentOf u t' β) := hlu (-ρ) hjmu t' htB β
          refine (envBound_sub_trans h1 h2).mono (le_of_eq ?_)
          rw [abs_of_nonpos (by linarith : t - (-ρ) ≤ 0),
            abs_of_nonpos (by linarith : (-ρ) - t' ≤ 0),
            abs_of_nonpos (by linarith : t - t' ≤ 0)]
          ring
        · -- left wing to right wing: both junctions
          have htC : t' ∈ Set.Icc ρ (ρ + r) := ⟨hC', ht'.2⟩
          rw [hqm t htA β, hqp t' htC β]
          have h1 : EnvBound q0 (L (∑ j, β j) * |t - (-ρ)|)
              (momentOf wm t β - momentOf wm (-ρ) β) := hlm t htA (-ρ) hjm β
          rw [hqmm β] at h1
          have h2 : EnvBound q0 (L (∑ j, β j) * |(-ρ) - ρ|)
              (momentOf u (-ρ) β - momentOf u ρ β) := hlu (-ρ) hjmu ρ hjpu β
          have h3 : EnvBound q0 (L (∑ j, β j) * |ρ - t'|)
              (momentOf wp ρ β - momentOf wp t' β) := hlp ρ hjp t' htC β
          rw [hqmp β] at h3
          refine ((envBound_sub_trans (envBound_sub_trans h1 h2) h3)).mono (le_of_eq ?_)
          rw [abs_of_nonpos (by linarith : t - (-ρ) ≤ 0),
            abs_of_nonpos (by linarith : (-ρ) - ρ ≤ 0),
            abs_of_nonpos (by linarith : ρ - t' ≤ 0),
            abs_of_nonpos (by linarith : t - t' ≤ 0)]
          ring
    · rcases le_total t' ρ with hB' | hC'
      · -- both in the middle
        have htB : t ∈ Set.Icc (-ρ) ρ := ⟨hA, by linarith⟩
        have htB' : t' ∈ Set.Icc (-ρ) ρ := ⟨by linarith, hB'⟩
        rw [hqu t htB β, hqu t' htB' β]
        exact hlu t htB t' htB' β
      · have htC' : t' ∈ Set.Icc ρ (ρ + r) := ⟨hC', ht'.2⟩
        rcases le_total t ρ with hB | hC
        · -- middle to right wing: one junction, at `ρ`
          have htB : t ∈ Set.Icc (-ρ) ρ := ⟨hA, hB⟩
          rw [hqu t htB β, hqp t' htC' β]
          have h1 : EnvBound q0 (L (∑ j, β j) * |t - ρ|)
              (momentOf u t β - momentOf u ρ β) := hlu t htB ρ hjpu β
          have h2 : EnvBound q0 (L (∑ j, β j) * |ρ - t'|)
              (momentOf wp ρ β - momentOf wp t' β) := hlp ρ hjp t' htC' β
          rw [hqmp β] at h2
          refine (envBound_sub_trans h1 h2).mono (le_of_eq ?_)
          rw [abs_of_nonpos (by linarith : t - ρ ≤ 0),
            abs_of_nonpos (by linarith : ρ - t' ≤ 0),
            abs_of_nonpos (by linarith : t - t' ≤ 0)]
          ring
        · -- both in the right wing
          have htC : t ∈ Set.Icc ρ (ρ + r) := ⟨hC, by linarith [ht.2]⟩
          rw [hqp t htC β, hqp t' htC' β]
          exact hlp t htC t' htC' β
  refine ⟨?_, ?_, ?_⟩
  · -- `hsm`
    intro t ht m
    rw [window_zero] at ht
    rcases stitch_mem_cases ht with h | h | h
    · rw [hvm t h]
      exact hm.hsm t (hMm t h) m
    · rw [hvu t h]
      exact hu.hsm t (hMu t h) m
    · rw [hvp t h]
      exact hp.hsm t (hMp t h) m
  · -- `henv`
    intro t ht β
    rw [window_zero] at ht
    rcases stitch_mem_cases ht with h | h | h
    · rw [hqm t h β]
      exact hm.henv t (hMm t h) β
    · rw [hqu t h β]
      exact hu.henv t (hMu t h) β
    · rw [hqp t h β]
      exact hp.henv t (hMp t h) β
  · -- `hlip`
    intro t ht t' ht' β
    rw [window_zero] at ht ht'
    rcases le_total t t' with hle | hle
    · exact key t ht t' ht' hle β
    · have h := key t' ht' t ht hle β
      rw [abs_sub_comm t' t] at h
      exact envBound_sub_symm h

/-! ## Item Cg3 — the graded Duhamel identity survives the stitch -/

/-- **Every moment of the stitched field solves the Duhamel equation from `0` on the whole long
interval.**

Three cases, one per piece, exactly as at order `0`.

* **Middle** (`t ∈ [−ρ, ρ]`). The stitched field *is* `u` there, hence so are all its moments, and
  the integrand agrees with `u`'s on `Set.uIcc 0 t ⊆ [−ρ, ρ]`: this is `hduh_u` verbatim.
* **Right** (`t ∈ [ρ, ρ + r]`). `hduh_p` is based at `ρ`, not at `0`. Compose it with `hduh_u` at
  the junction `ρ` and join `∫_0^ρ` to `∫_ρ^t` by `Limit.regProfileRhs_integral_split`. Both
  integrands are replaced by the stitched field's on the **closed** intervals `[0, ρ]` and `[ρ, t]`
  (`intervalIntegral.integral_congr`), which is legitimate exactly because `Limit.stitch_eq_right`
  holds at the junction too.
* **Left** (`t ∈ [−(ρ + r), −ρ]`). The mirror image at `−ρ`.

Integrability of the stitched integrand on every sub-interval is
`Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` applied to the stitched class of
`Limit.regIterHi_stitch`, transported by `IntervalIntegrable.mono_set`.

⚠ Unlike order `0`'s `Limit.duhamel_stitch`, the equilibrium's continuity hypothesis is needed at
**every** multi-index (`hf0cont`), not only at `0`: the graded integrand's background term reads
`Limit.gradVCoeff f0 β`, which sees `f0 β` and `f0 (β − e_j)`.

Interval and regime: `0 ≤ ρ`, `0 ≤ r`, every `0 < ε`, every `0 ≤ q0`, every `d`, every `β`.

Faithfulness: exact — `eq:P10-D-duhamel` for the stitched field's `β`-th moment, at every `β`, on
`[−(ρ + r), ρ + r]`. -/
theorem momentOf_duhamel_stitch {ε q0 ρ r : ℝ} {S L : ℕ → ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), Continuous (f0 γ m))
    {u wm wp : ℝ → MixedCoeffField d d}
    (hu : RegIterHi q0 S L 0 ρ u) (hm : RegIterHi q0 S L (-ρ) r wm)
    (hp : RegIterHi q0 S L ρ r wp) (hmp : wp ρ = u ρ) (hmm : wm (-ρ) = u (-ρ))
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hduh_u : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf u t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf u s) β k η)
    (hduh_p : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf wp t β k η
        = momentOf u ρ β k η + ∫ s in ρ..t, regProfileRhs ε W f0 s (momentOf wp s) β k η)
    (hduh_m : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf wm t β k η
        = momentOf u (-ρ) β k η + ∫ s in (-ρ)..t, regProfileRhs ε W f0 s (momentOf wm s) β k η) :
    ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf (stitch u wm wp ρ) t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t,
            regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η := by
  -- `momentOf` reads its field at one time only: a field equality transports the whole family
  have hMO : ∀ (c c' : ℝ → MixedCoeffField d d) (t : ℝ), c t = c' t →
      momentOf c t = momentOf c' t := by
    intro c c' t h
    funext γ m ξ
    simp only [momentOf_apply, h]
  have hρr : (0 : ℝ) ≤ ρ + r := by linarith
  have hv : RegIterHi q0 S L 0 (ρ + r) (stitch u wm wp ρ) :=
    regIterHi_stitch hu hm hp hmp hmm hρ hr
  have huIcc : Set.uIcc (-(ρ + r)) (ρ + r) = Set.Icc (-(ρ + r)) (ρ + r) :=
    Set.uIcc_of_le (by linarith)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, hρ⟩
  intro t ht β k η
  -- integrability of the stitched integrand between any two times of the long interval
  have hR : ∀ a ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ b ∈ Set.Icc (-(ρ + r)) (ρ + r),
      IntervalIntegrable
        (fun s => regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η) volume a b := by
    intro a ha b hb
    have h1 := RegIterHi.intervalIntegrable_regProfileRhs_momentOf (t := -(ρ + r)) hε hq0 hρr W
      hv hf0cont β k η (by rw [window_zero]; exact ⟨le_refl _, by linarith⟩)
    have h2 := RegIterHi.intervalIntegrable_regProfileRhs_momentOf (t := ρ + r) hε hq0 hρr W
      hv hf0cont β k η (by rw [window_zero]; exact ⟨by linarith, le_refl _⟩)
    have hbig : IntervalIntegrable
        (fun s => regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η)
        volume (-(ρ + r)) (ρ + r) := h1.symm.trans h2
    refine hbig.mono_set ?_
    refine Set.uIcc_subset_uIcc ?_ ?_
    · rw [huIcc]; exact ha
    · rw [huIcc]; exact hb
  rcases stitch_mem_cases ht with hL | hM | hRt
  · -- the left wing
    have hmm' : (-ρ) ∈ Set.Icc (-(ρ + r)) (ρ + r) := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-(ρ + r)) (ρ + r) := ⟨by linarith, by linarith⟩
    have htbig : t ∈ Set.Icc (-(ρ + r)) (ρ + r) := ht
    rw [hMO (stitch u wm wp ρ) wm t (stitch_eq_left hρ hmm hL), hduh_m t hL β k η,
      hduh_u (-ρ) ⟨le_refl _, by linarith⟩ β k η]
    have e1 : (∫ s in (0 : ℝ)..(-ρ), regProfileRhs ε W f0 s (momentOf u s) β k η)
        = ∫ s in (0 : ℝ)..(-ρ),
            regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-ρ) ρ :=
        Set.uIcc_subset_Icc hmem0 ⟨le_refl _, by linarith⟩ hs
      change regProfileRhs ε W f0 s (momentOf u s) β k η
          = regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η
      rw [hMO (stitch u wm wp ρ) u s (stitch_eq_mid (wm := wm) (wp := wp) hsm)]
    have e2 : (∫ s in (-ρ)..t, regProfileRhs ε W f0 s (momentOf wm s) β k η)
        = ∫ s in (-ρ)..t, regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-(ρ + r)) (-ρ) :=
        Set.uIcc_subset_Icc ⟨by linarith, le_refl _⟩ hL hs
      change regProfileRhs ε W f0 s (momentOf wm s) β k η
          = regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η
      rw [hMO (stitch u wm wp ρ) wm s (stitch_eq_left (u := u) (wp := wp) (r := r) hρ hmm hsm)]
    rw [e1, e2, add_assoc,
      regProfileRhs_integral_split k η (hR 0 h0 (-ρ) hmm') (hR (-ρ) hmm' t htbig)]
  · -- the middle
    rw [hMO (stitch u wm wp ρ) u t (stitch_eq_mid hM), hduh_u t hM β k η]
    have e1 : (∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf u s) β k η)
        = ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-ρ) ρ := Set.uIcc_subset_Icc hmem0 hM hs
      change regProfileRhs ε W f0 s (momentOf u s) β k η
          = regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η
      rw [hMO (stitch u wm wp ρ) u s (stitch_eq_mid (wm := wm) (wp := wp) hsm)]
    rw [e1]
  · -- the right wing
    have hmp' : ρ ∈ Set.Icc (-(ρ + r)) (ρ + r) := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-(ρ + r)) (ρ + r) := ⟨by linarith, by linarith⟩
    have htbig : t ∈ Set.Icc (-(ρ + r)) (ρ + r) := ht
    rw [hMO (stitch u wm wp ρ) wp t (stitch_eq_right hρ hmp hRt), hduh_p t hRt β k η,
      hduh_u ρ ⟨by linarith, le_refl _⟩ β k η]
    have e1 : (∫ s in (0 : ℝ)..ρ, regProfileRhs ε W f0 s (momentOf u s) β k η)
        = ∫ s in (0 : ℝ)..ρ, regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-ρ) ρ :=
        Set.uIcc_subset_Icc hmem0 ⟨by linarith, le_refl _⟩ hs
      change regProfileRhs ε W f0 s (momentOf u s) β k η
          = regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η
      rw [hMO (stitch u wm wp ρ) u s (stitch_eq_mid (wm := wm) (wp := wp) hsm)]
    have e2 : (∫ s in ρ..t, regProfileRhs ε W f0 s (momentOf wp s) β k η)
        = ∫ s in ρ..t, regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc ρ (ρ + r) :=
        Set.uIcc_subset_Icc ⟨le_refl _, by linarith⟩ hRt hs
      change regProfileRhs ε W f0 s (momentOf wp s) β k η
          = regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η
      rw [hMO (stitch u wm wp ρ) wp s (stitch_eq_right (u := u) (wm := wm) (r := r) hρ hmp hsm)]
    rw [e1, e2, add_assoc,
      regProfileRhs_integral_split k η (hR 0 h0 ρ hmp') (hR ρ hmp' t htbig)]

/-! ## Item Cg5 — one graded extension step -/

/-- **One step of the graded continuation induction.**

From a graded Duhamel-from-`0` solution `u` on `[−ρ, ρ]` inside the graded budget, produce a
solution `v` on the **longer** interval `[−(ρ + r), ρ + r]` that extends `u` and again obeys the
graded barrier `B : ℕ → ℝ` at every order.

The construction is: run the base-time-general graded local theory
(`Limit.regIterHi_picardLimitZero`, `Limit.momentOf_picardLimitZero_base_time`,
`Limit.momentOf_picardLimitZero_duhamel`) at base times `±ρ` with graded data `momentOf u (±ρ)`,
then stitch (`Limit.regIterHi_stitch`, `Limit.momentOf_duhamel_stitch`).

**The graded barrier is used twice, and both uses are essential.**

1. On `u`, to know `∀ β, EnvBound q0 (B (∑ j, β j)) (momentOf u (±ρ) β)` — the graded step family
   `hstepHi` only supplies a `Limit.PicardSetupHi` at data inside the barrier, so the wings cannot
   be started without it.
2. On the *stitched* field `v`, to pull its envelope from the budget
   `Limit.momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B` back down to `B`, at every order at once.
   Without this the next step would have to start from a strictly larger budget and the induction
   would not close.

The second use is the only place where the barrier's quantification over **all** graded
Duhamel-from-`0` solutions with the datum `f_in` — rather than over the constructed one — is
consumed, and it is why that quantification is not circular.

The junction restart needs no new construction: `Limit.isVelocityMomentFamily_momentOf` is
unconditional, `hclass.hsm` supplies smoothness at `±ρ` after `Limit.momentOf_zero`, and the graded
envelope at the junction is the barrier's first use. There is no intermediate `Limit.MomentData`
term (GATE 2: flat hypotheses).

⚠ **`hbarrierHi` additionally asks its `w` for smooth velocity fibres, an interval-integrable
graded right-hand side at every order, and an a-priori graded envelope bound on the window with
some `S : ℕ → ℝ`** (GATE P20-C branches (C-i) and (C-i′)). Both applications supply all three
conjuncts for free from a `Limit.RegIterHi` class already in hand — `hclass` at the first use,
`Limit.regIterHi_stitch`'s output at the second — via `RegIterHi.hsm`,
`Limit.RegIterHi.intervalIntegrable_regProfileRhs_momentOf` and `RegIterHi.henv` (at
`S := Limit.momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B`, the graded analogue of order `0`'s
`B + 1`). Weakening the hypothesis strengthens this theorem
(`DEC-P20-barrier-regularity-hypotheses`, `DEC-P20-barrier-local-boundedness-graded`).

⚠ **`hbarrierHi` is asked for only at horizons `σ ≤ T`** (GATE P20-A branch (A-i), graded form).
Both uses are at `σ ∈ {ρ, ρ + r}`, and `ρ + r ≤ T`, so nothing is lost; what is gained is that the
single graded `B : ℕ → ℝ` is now read as the value at `T` of a bi-graded `B : ℝ → ℕ → ℝ`, and the
restricted hypothesis follows from the bi-graded barrier by `Limit.EnvBound.mono` against horizon
monotonicity. The unrestricted form asks for one order-graded constant at every horizon, which
`prop:P00-continuation` does not prove (`MATH-P20-apriori-barrier`,
`DEC-P20-barrier-horizon-uniform`).

⚠ **`hf0cont` is an explicit hypothesis**, not read off `Pp.hdata` as it was before GATE C: the
first barrier application now needs the graded integrand's interval-integrability, which needs the
equilibrium's continuity at every multi-index, *before* the wing setup that used to supply it can
be built. See the module docstring.

Interval and regime: `0 ≤ ρ`, `0 ≤ r`, `ρ + r ≤ T` (so that both wings' base points `±ρ` satisfy
`|±ρ| + r ≤ T`); every `d`, every `0 < ε`, every `0 ≤ q0`, every `β` with no truncation. The common
graded Lipschitz function of all three pieces is
`Limit.rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0 (Limit.momentBudget d hε q0 r T C_W (B 0 + 1)
Sf0 B)`, evaluated at the **absolute** horizon `T` and therefore independent of the base time.

Faithfulness: weaker: the a-priori bound of `prop:P00-continuation` is a hypothesis (`hbarrierHi`,
the graded restatement of `MATH-P20-apriori-barrier`) rather than a theorem. Unlike order
`0`'s `Limit.exists_duhamel_extend` this is **not** restricted to `α = 0` and **not** truncated in
`β`; that is the one disclosed narrowing it does not carry. -/
theorem exists_duhamelHi_extend {ε q0 C_W gamma T r ρ : ℝ} {B Sf0 : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hr : 0 ≤ r)
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ (γ : Fin d → ℕ) (m : LatticeVec d), Continuous (f0 γ m))
    (hstepHi : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ g_in : (Fin d → ℕ) → MixedCoeffField d d,
      IsVelocityMomentFamily g_in →
      (∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => g_in 0 m (xToEuclidean ζ))) →
      (∀ α : Fin d → ℕ, EnvBound q0 (B (∑ j, α j)) (g_in α)) →
        PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 B (B 0 + 1) W f0 g_in)
    (hbarrierHi : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ → σ ≤ T →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d,
        ContDiff ℝ ∞ (fun ζ : X d => w t k (xToEuclidean ζ))) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable
          (fun s => regProfileRhs ε W f0 s (momentOf w s) β k η) volume 0 t) →
      (∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
        EnvBound q0 (S (∑ j, β j)) (momentOf w t β)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
          (η : EuclideanSpace ℝ (Fin d)),
        momentOf w t β k η
          = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η) →
      ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, EnvBound q0 (B (∑ j, β j)) (momentOf w t β))
    (hρ : 0 ≤ ρ) (hρT : ρ + r ≤ T) {u : ℝ → MixedCoeffField d d}
    (hclass : RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
      (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
        (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) 0 ρ u)
    (hduh : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf u t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf u s) β k η) :
    ∃ v : ℝ → MixedCoeffField d d,
      (∀ t ∈ Set.Icc (-ρ) ρ, v t = u t)
        ∧ RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
            (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
              (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) 0 (ρ + r) v
        ∧ (∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ β : Fin d → ℕ,
            EnvBound q0 (B (∑ j, β j)) (momentOf v t β))
        ∧ ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
            (η : EuclideanSpace ℝ (Fin d)),
            momentOf v t β k η
              = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf v s) β k η := by
  -- the two regularity conjuncts GATE P20-C branch (C-i) adds, for the incoming solution `u`
  have husm : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => u t k (xToEuclidean ζ)) :=
    fun t ht k => hclass.hsm t (by rw [window_zero]; exact ht) k
  have huint : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhs ε W f0 s (momentOf u s) β k η) volume 0 t :=
    fun t ht β k η => RegIterHi.intervalIntegrable_regProfileRhs_momentOf hε hq0 hρ W hclass
      hf0cont β k η (by rw [window_zero]; exact ht)
  -- the a-priori graded local envelope bound GATE P20-C branch (C-i′) adds: the class's own `henv`
  have huenv : ∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ,
      EnvBound q0 (S (∑ j, β j)) (momentOf u t β) :=
    ⟨momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B,
      fun t ht β => hclass.henv t (by rw [window_zero]; exact ht) β⟩
  -- FIRST use of the graded barrier: the junction data lie inside the barrier at every order
  have hub : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ β : Fin d → ℕ,
      EnvBound q0 (B (∑ j, β j)) (momentOf u t β) :=
    hbarrierHi ρ u hρ (by linarith) husm huint huenv hduh
  have hjp : ρ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, le_refl _⟩
  have hjm : (-ρ) ∈ Set.Icc (-ρ) ρ := ⟨le_refl _, by linarith⟩
  -- the junction data's `α = 0` fibres are smooth, which is `hclass.hsm` after `momentOf_zero`
  have hsmp : ∀ m : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => momentOf u ρ 0 m (xToEuclidean ζ)) := by
    intro m
    rw [momentOf_zero]
    exact hclass.hsm ρ (by rw [window_zero]; exact hjp) m
  have hsmm : ∀ m : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => momentOf u (-ρ) 0 m (xToEuclidean ζ)) := by
    intro m
    rw [momentOf_zero]
    exact hclass.hsm (-ρ) (by rw [window_zero]; exact hjm) m
  -- the two wings' graded setups, at the base points `±ρ`
  have hwinp : |ρ| + r ≤ T := by rw [abs_of_nonneg hρ]; linarith
  have hwinm : |(-ρ)| + r ≤ T := by rw [abs_neg, abs_of_nonneg hρ]; linarith
  set Pp := hstepHi ρ hwinp (momentOf u ρ) (isVelocityMomentFamily_momentOf u ρ) hsmp
    (hub ρ hjp) with hPp
  set Pm := hstepHi (-ρ) hwinm (momentOf u (-ρ)) (isVelocityMomentFamily_momentOf u (-ρ)) hsmm
    (hub (-ρ) hjm) with hPm
  set wp : ℝ → MixedCoeffField d d := picardLimitZero ε W f0 ρ (momentOf u ρ 0) with hwp
  set wm : ℝ → MixedCoeffField d d := picardLimitZero ε W f0 (-ρ) (momentOf u (-ρ) 0) with hwm
  -- both wings carry the SAME graded budget and Lipschitz function: neither depends on `t0`
  have hclp : RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
      (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
        (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) ρ r wp :=
    regIterHi_picardLimitZero Pp
  have hclm : RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
      (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
        (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) (-ρ) r wm :=
    regIterHi_picardLimitZero Pm
  -- the junction matchings
  have hmp : wp ρ = u ρ := by
    have h : wp ρ = momentOf u ρ 0 := picardLimitZero_base_time Pp.hbase
    rw [h, momentOf_zero]
  have hmm : wm (-ρ) = u (-ρ) := by
    have h : wm (-ρ) = momentOf u (-ρ) 0 := picardLimitZero_base_time Pm.hbase
    rw [h, momentOf_zero]
  -- the wings' graded Duhamel identities, based at `±ρ`
  have hduh_p : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      momentOf wp t β k η
        = momentOf u ρ β k η + ∫ s in ρ..t, regProfileRhs ε W f0 s (momentOf wp s) β k η := by
    intro t ht β k η
    exact momentOf_picardLimitZero_duhamel Pp ⟨by linarith [ht.1], ht.2⟩ β k η
  have hduh_m : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      momentOf wm t β k η
        = momentOf u (-ρ) β k η + ∫ s in (-ρ)..t, regProfileRhs ε W f0 s (momentOf wm s) β k η := by
    intro t ht β k η
    exact momentOf_picardLimitZero_duhamel Pm ⟨by linarith [ht.1], by linarith [ht.2]⟩ β k η
  -- the stitched field, its class, and its graded Duhamel identity
  have hρr : (0 : ℝ) ≤ ρ + r := by linarith
  have hvclass : RegIterHi q0 (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)
      (rhsMomentBound d hε q0 T C_W (B 0 + 1) Sf0
        (momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B)) 0 (ρ + r) (stitch u wm wp ρ) :=
    regIterHi_stitch hclass hclm hclp hmp hmm hρ hr
  have hstitch := momentOf_duhamel_stitch hε hq0 hf0cont hclass hclm hclp hmp hmm hρ hr hduh
    hduh_p hduh_m
  -- the same two regularity conjuncts for the stitched field, from its own graded class
  have hvsm : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => stitch u wm wp ρ t k (xToEuclidean ζ)) :=
    fun t ht k => hvclass.hsm t (by rw [window_zero]; exact ht) k
  have hvint : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable
        (fun s => regProfileRhs ε W f0 s (momentOf (stitch u wm wp ρ) s) β k η) volume 0 t :=
    fun t ht β k η => RegIterHi.intervalIntegrable_regProfileRhs_momentOf hε hq0 hρr W hvclass
      hf0cont β k η (by rw [window_zero]; exact ht)
  have hvenv : ∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ β : Fin d → ℕ,
      EnvBound q0 (S (∑ j, β j)) (momentOf (stitch u wm wp ρ) t β) :=
    ⟨momentBudget d hε q0 r T C_W (B 0 + 1) Sf0 B,
      fun t ht β => hvclass.henv t (by rw [window_zero]; exact ht) β⟩
  refine ⟨stitch u wm wp ρ, fun t ht => stitch_eq_mid ht, hvclass, ?_, hstitch⟩
  -- SECOND use of the barrier: the graded budget is pulled back down to `B`, at every order at once
  exact hbarrierHi (ρ + r) (stitch u wm wp ρ) hρr hρT hvsm hvint hvenv hstitch

end

end Limit

end LandauDamping
