import LandauDamping.Limit.Existence.Glue

/-!
# P20a Part C, Layer J1 — stitching two adjacent local solutions into one

The extension apparatus that `MATH-P20-basetime-picard` blocked on. Base-time-general local
existence (P20a Part A) produces a solution on *any* window `[t0 − r, t0 + r]` with
`|t0| + r ≤ T`; this file turns two such windows, hung on the ends of an existing solution, into a
**single** field on the longer interval that still solves the Duhamel equation *from `0`*.

## The three pieces and the one operation

Given a solution `u` on `[−ρ, ρ]`, a solution `wp` on the right window `[ρ − r, ρ + r]` with datum
`u ρ` at its base time `ρ`, and a solution `wm` on the left window `[−ρ − r, −ρ + r]` with datum
`u (−ρ)`, the field

    stitch u wm wp ρ t = if t < −ρ then wm t else if t ≤ ρ then u t else wp t

is defined on all of `ℝ` and agrees with each piece on the closed set where that piece is in
charge. `Limit.stitch_eq_right` and `Limit.stitch_eq_left` need the matching hypotheses
`wp ρ = u ρ`, `wm (−ρ) = u (−ρ)` precisely because the overlap is asserted on the **closed**
intervals `[ρ, ρ + r]` and `[−(ρ + r), −ρ]`, which meet the middle piece at the junction points.
That is deliberate: closed overlap identities are what let `Limit.duhamel_stitch` rewrite the
integrand by `intervalIntegral.integral_congr` on `Set.uIcc`, with no null-set argument anywhere.

## The two substantive facts

* `Limit.regIterZero_stitch` — the stitched field is still in the iterate class, on
  `[−(ρ + r), ρ + r]`. `henv` and `hfib` are per-time and follow from whichever piece the time lies
  in. **`hlip` is the only non-trivial field**: for `t` and `t'` in *different* pieces the junction
  between them has to be inserted, and the Lipschitz constants add correctly only because
  `|t − j| + |j − t'| = |t − t'|` when the junction `j` lies between `t` and `t'`. A pair
  straddling *both* junctions needs both insertions. The three pieces must share one constant `L`,
  which they do: every piece produced by `Limit.exists_picardSetup` at the same **absolute**
  horizon `T` has `L = Limit.rhsEnvConst d hε q0 T C_W Sf0 S`, independent of its base time. That
  is a payoff of GATE P20a-A branch (A-i) over (A-ii), where the constant would move with the base
  point and the three pieces would not share it.
* `Limit.duhamel_stitch` — the Duhamel identity **from `0`** holds for the stitched field on the
  whole longer interval. Three cases. In the middle it is the middle piece's own identity. On the
  right, the right piece's identity is based at `ρ`, so it must be composed with the middle
  piece's identity at `ρ` and the two integrals joined by
  `intervalIntegral.integral_add_adjacent_intervals` (`Limit.regProfileRhsZero_integral_split`).
  The left case is the mirror image at `−ρ`.

## The extension step

`Limit.exists_duhamel_extend` is one step of the continuation induction, and it consumes the
a-priori barrier hypothesis (GATE P20a-C branch (C-i)) **twice**:

1. once on `u`, to know `EnvBound q0 B (u (±ρ))` — the datum radius the step family needs;
2. once on the *stitched* field, to pull its envelope back from the ball radius `B + 1` down to the
   barrier `B`.

The second use is what makes the induction close: without it each step would enlarge the ball and
the next step's step family would no longer apply. It is also the only place where the barrier's
quantification over **all** Duhamel solutions (not just the constructed one) is used, and it is
why that quantification is not circular.

⚠ **The quantified `w` now carries fibre continuity and interval-integrability (GATE P20-C branch
(C-i)).** The landed `hbarrier` quantified over an *arbitrary* `w : ℝ → MixedCoeffField d d` with
no regularity whatsoever, only the pointwise Duhamel identity — and Lean's `∫ s in 0..t` returns
`0` on a non-integrable integrand, so a `w` that is integrable at some `(k, η)` and not at others
satisfies that identity with junk and is nonetheless asked to obey the envelope bound. Adding the
two conjuncts is a strict *weakening* of the hypothesis, hence a strict strengthening of every
theorem in this file, and it is **free at both applications**: the constructed field is in
`Limit.RegIterZero` at each use, whose `hfib` field *is* the first conjunct and whose class
membership feeds `Limit.intervalIntegrable_regProfileRhsZero` for the second
(`DEC-P20-barrier-regularity-hypotheses`).

⚠ **And it now carries an a-priori local envelope bound (GATE P20-C branch (C-i′), 2026-08-29).**
The third conjunct is `∃ S, ∀ t ∈ [−σ, σ], EnvBound q0 S (w t)`, with `S` existentially bound and
**absent from the barrier's conclusion**: the Lean transcription of the source's standing
`f_ε ∈ C([0,T]; X_*)`. It is what `Limit.barrier_regProfileRhsZero` needed and neither of C-i's two
slots supplies — both are pointwise in `(k, η)`, so `Limit.envSup q0 (w ·)` is lower
semicontinuous and may be `+∞` at every positive time, and the openness half of a continuous
induction has no input. It is free at both applications here for the same reason the other two are:
the `Limit.RegIterZero` class in hand at each use has this as its `henv` field verbatim, at
`S := B + 1` (`DEC-P20-barrier-local-boundedness`).

⚠ **The barrier hypothesis is now restricted to horizons `σ ≤ T` (GATE P20-A branch (A-i)).** The
constant `B` of this file is a *single* real, as before, but it is no longer claimed to serve every
horizon: it is the value at the **absolute** horizon `T` of the horizon-graded barrier
`B : ℝ → ℝ` that `Limit/Existence/Continuation.lean` carries, and the extension induction never
looks past `T`. Restricting the quantifier is a strict *weakening* of the hypothesis, hence a
strict strengthening of every theorem in this file; what it buys is that the hypothesis is now
derivable from the graded barrier by one `Limit.EnvBound.mono` against `Monotone B`, which the
single-`B` form was not — `prop:P00-continuation`'s constant grows with the horizon
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`. The middle interval is `[−ρ, ρ]` with `0 ≤ ρ`, each
wing has elapsed radius `0 ≤ r`, and the extension step additionally needs `ρ + r ≤ T` so that
both wings' base points `±ρ` are admissible for the absolute horizon `T`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation`.
`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel` (`:1694`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Envelope algebra for the junction insertion

Two one-line facts about `Limit.EnvBound` that `Limit.regIterZero_stitch`'s `hlip` field needs and
that the landed `Limit/Existence/Envelope.lean` does not carry in this spelling: the triangle
inequality *through an intermediate field*, and the symmetry of a difference. -/

/-- **Junction insertion.** An envelope bound on `x − y` and one on `y − z` add to a bound on
`x − z`. This is `Limit.EnvBound.add` in the `c - c'` spelling that `Limit.RegIterZero.hlip`
produces, and it is the step that inserts a stitch point between two times lying in different
pieces.

Faithfulness: exact (helper). -/
theorem envBound_sub_trans {q0 A B : ℝ} {x y z : MixedCoeffField d d}
    (h1 : EnvBound q0 A (x - y)) (h2 : EnvBound q0 B (y - z)) :
    EnvBound q0 (A + B) (x - z) := by
  intro k η
  have e1 : (x - y) k η = x k η - y k η := rfl
  have e2 : (y - z) k η = y k η - z k η := rfl
  have e3 : (x - z) k η = x k η - z k η := rfl
  have h1' := h1 k η
  have h2' := h2 k η
  rw [e1] at h1'
  rw [e2] at h2'
  rw [e3]
  have hw : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
    Real.rpow_nonneg (mixedBracket_nonneg _ _) _
  have hsplit : x k η - z k η = (x k η - y k η) + (y k η - z k η) := by ring
  have htri : ‖x k η - z k η‖ ≤ ‖x k η - y k η‖ + ‖y k η - z k η‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left htri hw]

/-- **A difference envelope is symmetric.** Used to halve `Limit.regIterZero_stitch`'s `hlip` case
analysis to the ordered pairs `t ≤ t'`.

Faithfulness: exact (helper). -/
theorem envBound_sub_symm {q0 S : ℝ} {x y : MixedCoeffField d d}
    (h : EnvBound q0 S (x - y)) : EnvBound q0 S (y - x) := by
  intro k η
  have e1 : (y - x) k η = y k η - x k η := rfl
  have e2 : (x - y) k η = x k η - y k η := rfl
  have h' := h k η
  rw [e2] at h'
  rw [e1, show y k η - x k η = -(x k η - y k η) by ring, norm_neg]
  exact h'

/-! ## The base-`0` window, in the symmetric spelling -/

/-- The window of `Limit.RegIterZero q0 S L 0 ρ`, written symmetrically. Every statement in this
file about a base-`0` class quotes `Set.Icc (-ρ) ρ`, while the class itself quotes
`Set.Icc (0 - ρ) (0 + ρ)`; this is the one rewrite that reconciles them.

Faithfulness: exact (helper). -/
theorem window_zero (ρ : ℝ) : Set.Icc (0 - ρ) (0 + ρ) = Set.Icc (-ρ) ρ := by
  rw [zero_sub, zero_add]

/-- **The class shrinks freely in the window radius**, at a fixed base time — the three fields are
universally quantified over the window, and a smaller window is a subset.

Faithfulness: exact (helper). -/
theorem RegIterZero.mono_radius {q0 S L t0 r r' : ℝ} {c : ℝ → MixedCoeffField d d}
    (h : RegIterZero q0 S L t0 r c) (hle : r' ≤ r) : RegIterZero q0 S L t0 r' c := by
  have hsub : Set.Icc (t0 - r') (t0 + r') ⊆ Set.Icc (t0 - r) (t0 + r) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨fun t ht => h.henv t (hsub ht), fun t ht t' ht' => h.hlip t (hsub ht) t' (hsub ht'),
    fun t ht => h.hfib t (hsub ht)⟩

/-! ## Item C1 — splitting the Duhamel integral at an intermediate time -/

/-- **The Duhamel integral splits at any intermediate time.** `∫_0^{t1} + ∫_{t1}^t = ∫_0^t`, which
is what turns a *base-`t1`* Duhamel identity into a base-`0` one once the value at `t1` is known.

No interval membership is needed: `intervalIntegral.integral_add_adjacent_intervals` asks only for
integrability on the two pieces, and the two pieces are exactly what
`Limit.intervalIntegrable_regProfileRhsZero` supplies on any window.

Interval and regime: any `t1`, `t` for which the two integrability hypotheses hold; every `d`,
every `ε`.

Faithfulness: exact (helper). -/
theorem regProfileRhsZero_integral_split {ε : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c : ℝ → MixedCoeffField d d} {t1 t : ℝ}
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h1 : IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume 0 t1)
    (h2 : IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume t1 t) :
    (∫ s in (0 : ℝ)..t1, regProfileRhsZero ε W f0 s (c s) k η)
        + ∫ s in t1..t, regProfileRhsZero ε W f0 s (c s) k η
      = ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c s) k η :=
  intervalIntegral.integral_add_adjacent_intervals h1 h2

/-! ## Item C2 — the stitched field and its three unfoldings -/

/-- **The stitched field.** The middle piece `u` is in charge on `[−ρ, ρ]`, the right piece `wp`
strictly to the right of `ρ`, the left piece `wm` strictly to the left of `−ρ`.

Total in `t`: outside the intervals where the pieces are meaningful the value is whatever the
pieces happen to be, which is harmless because every statement below carries a membership
hypothesis.

Faithfulness: exact (a definition; no source label). -/
def stitch (u wm wp : ℝ → MixedCoeffField d d) (ρ : ℝ) : ℝ → MixedCoeffField d d :=
  fun t => if t < -ρ then wm t else if t ≤ ρ then u t else wp t

/-- The stitched field on the middle interval. No matching hypothesis: the middle piece is the
`else`-branch's own value. -/
theorem stitch_eq_mid {u wm wp : ℝ → MixedCoeffField d d} {ρ t : ℝ}
    (ht : t ∈ Set.Icc (-ρ) ρ) : stitch u wm wp ρ t = u t := by
  simp only [stitch]
  rw [if_neg (not_lt.mpr ht.1), if_pos ht.2]

/-- The stitched field on the **closed** right overlap `[ρ, ρ + r]`. At the junction `t = ρ` the
definition returns `u ρ`, so the identity needs the matching hypothesis `wp ρ = u ρ` — which is
exactly what makes the overlap closed and lets `Limit.duhamel_stitch` avoid a null-set argument. -/
theorem stitch_eq_right {u wm wp : ℝ → MixedCoeffField d d} {ρ r t : ℝ} (hρ : 0 ≤ ρ)
    (hmatch : wp ρ = u ρ) (ht : t ∈ Set.Icc ρ (ρ + r)) : stitch u wm wp ρ t = wp t := by
  simp only [stitch]
  have h1 : ¬ (t < -ρ) := not_lt.mpr (by linarith [ht.1])
  rw [if_neg h1]
  by_cases h : t ≤ ρ
  · have hteq : t = ρ := le_antisymm h ht.1
    rw [if_pos h, hteq]
    exact hmatch.symm
  · rw [if_neg h]

/-- The stitched field on the **closed** left overlap `[−(ρ + r), −ρ]`, the mirror of
`Limit.stitch_eq_right`. -/
theorem stitch_eq_left {u wm wp : ℝ → MixedCoeffField d d} {ρ r t : ℝ} (hρ : 0 ≤ ρ)
    (hmatch : wm (-ρ) = u (-ρ)) (ht : t ∈ Set.Icc (-(ρ + r)) (-ρ)) :
    stitch u wm wp ρ t = wm t := by
  simp only [stitch]
  by_cases h : t < -ρ
  · rw [if_pos h]
  · have hteq : t = -ρ := le_antisymm ht.2 (not_lt.mp h)
    rw [if_neg h, if_pos (by rw [hteq]; linarith : t ≤ ρ), hteq]
    exact hmatch.symm

/-- **Every time of the long interval belongs to one of the three closed pieces.** The trichotomy
that `Limit.regIterZero_stitch`'s per-time fields case on.

Faithfulness: exact (helper). -/
theorem stitch_mem_cases {ρ r t : ℝ} (ht : t ∈ Set.Icc (-(ρ + r)) (ρ + r)) :
    t ∈ Set.Icc (-(ρ + r)) (-ρ) ∨ t ∈ Set.Icc (-ρ) ρ ∨ t ∈ Set.Icc ρ (ρ + r) := by
  rcases le_total t (-ρ) with h | h
  · exact Or.inl ⟨ht.1, h⟩
  · rcases le_total t ρ with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h', ht.2⟩)

/-! ## Item C3 — the stitched field is still in the iterate class -/

/-- **Class preservation across two junctions.** If the middle piece is in the class on `[−ρ, ρ]`,
each wing is in the class on its own window with the **same** envelope radius `S` and the **same**
Lipschitz constant `L`, and the wings match the middle piece at the junctions, then the stitched
field is in the class on `[−(ρ + r), ρ + r]`.

`henv` and `hfib` are per-time and follow from whichever piece the time lies in
(`Limit.stitch_mem_cases` plus the three unfoldings of item C2).

**`hlip` is the substantive field.** For `t ≤ t'` in different pieces the junction between them is
inserted by `Limit.envBound_sub_trans`, and the constants add to the right thing because

    |t − j| + |j − t'| = |t − t'|   whenever  t ≤ j ≤ t' ,

which is `abs_of_nonpos` on each factor followed by `ring`. A pair straddling both junctions needs
both insertions, with the middle contribution `L·|(−ρ) − ρ| = 2Lρ`. The reduction to `t ≤ t'` is
`Limit.envBound_sub_symm` together with `abs_sub_comm`.

⚠ The three pieces must share **one** `L`. They do, because every piece produced at a common
absolute horizon `T` carries `L = Limit.rhsEnvConst d hε q0 T C_W Sf0 S`, which does not move with
the base time — GATE P20a-A branch (A-i).

Interval and regime: `0 ≤ ρ`, `0 ≤ r`; every `d`, every `q0`, every `S`, every `L`.

Faithfulness: exact (a class-preservation statement; no source label). -/
theorem regIterZero_stitch {q0 S L ρ r : ℝ} {u wm wp : ℝ → MixedCoeffField d d}
    (hu : RegIterZero q0 S L 0 ρ u) (hm : RegIterZero q0 S L (-ρ) r wm)
    (hp : RegIterZero q0 S L ρ r wp) (hmp : wp ρ = u ρ) (hmm : wm (-ρ) = u (-ρ))
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    RegIterZero q0 S L 0 (ρ + r) (stitch u wm wp ρ) := by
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
  -- the three pieces' Lipschitz fields, on their closed intervals
  have hlm : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ t' ∈ Set.Icc (-(ρ + r)) (-ρ),
      EnvBound q0 (L * |t - t'|) (wm t - wm t') :=
    fun t ht t' ht' => hm.hlip t (hMm t ht) t' (hMm t' ht')
  have hlp : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ t' ∈ Set.Icc ρ (ρ + r),
      EnvBound q0 (L * |t - t'|) (wp t - wp t') :=
    fun t ht t' ht' => hp.hlip t (hMp t ht) t' (hMp t' ht')
  have hlu : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ t' ∈ Set.Icc (-ρ) ρ,
      EnvBound q0 (L * |t - t'|) (u t - u t') :=
    fun t ht t' ht' => hu.hlip t (hMu t ht) t' (hMu t' ht')
  -- the junction memberships
  have hjm : (-ρ) ∈ Set.Icc (-(ρ + r)) (-ρ) := ⟨by linarith, le_refl _⟩
  have hjmu : (-ρ) ∈ Set.Icc (-ρ) ρ := ⟨le_refl _, by linarith⟩
  have hjp : ρ ∈ Set.Icc ρ (ρ + r) := ⟨le_refl _, by linarith⟩
  have hjpu : ρ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, le_refl _⟩
  -- the ordered half of `hlip`
  have key : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ t' ∈ Set.Icc (-(ρ + r)) (ρ + r), t ≤ t' →
      EnvBound q0 (L * |t - t'|) (stitch u wm wp ρ t - stitch u wm wp ρ t') := by
    intro t ht t' ht' hle
    rcases le_total t (-ρ) with hA | hA
    · -- `t` is in the left wing
      have htA : t ∈ Set.Icc (-(ρ + r)) (-ρ) := ⟨ht.1, hA⟩
      rcases le_total t' (-ρ) with hA' | hB'
      · -- both in the left wing
        rw [hvm t htA, hvm t' ⟨ht'.1, hA'⟩]
        exact hlm t htA t' ⟨ht'.1, hA'⟩
      · rcases le_total t' ρ with hB'' | hC'
        · -- left wing to middle: one junction, at `−ρ`
          have htB : t' ∈ Set.Icc (-ρ) ρ := ⟨hB', hB''⟩
          rw [hvm t htA, hvu t' htB]
          have h1 : EnvBound q0 (L * |t - (-ρ)|) (wm t - wm (-ρ)) := hlm t htA (-ρ) hjm
          rw [hmm] at h1
          have h2 : EnvBound q0 (L * |(-ρ) - t'|) (u (-ρ) - u t') := hlu (-ρ) hjmu t' htB
          refine (envBound_sub_trans h1 h2).mono (le_of_eq ?_)
          rw [abs_of_nonpos (by linarith : t - (-ρ) ≤ 0),
            abs_of_nonpos (by linarith : (-ρ) - t' ≤ 0),
            abs_of_nonpos (by linarith : t - t' ≤ 0)]
          ring
        · -- left wing to right wing: both junctions
          have htC : t' ∈ Set.Icc ρ (ρ + r) := ⟨hC', ht'.2⟩
          rw [hvm t htA, hvp t' htC]
          have h1 : EnvBound q0 (L * |t - (-ρ)|) (wm t - wm (-ρ)) := hlm t htA (-ρ) hjm
          rw [hmm] at h1
          have h2 : EnvBound q0 (L * |(-ρ) - ρ|) (u (-ρ) - u ρ) := hlu (-ρ) hjmu ρ hjpu
          have h3 : EnvBound q0 (L * |ρ - t'|) (wp ρ - wp t') := hlp ρ hjp t' htC
          rw [hmp] at h3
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
        rw [hvu t htB, hvu t' htB']
        exact hlu t htB t' htB'
      · have htC' : t' ∈ Set.Icc ρ (ρ + r) := ⟨hC', ht'.2⟩
        rcases le_total t ρ with hB | hC
        · -- middle to right wing: one junction, at `ρ`
          have htB : t ∈ Set.Icc (-ρ) ρ := ⟨hA, hB⟩
          rw [hvu t htB, hvp t' htC']
          have h1 : EnvBound q0 (L * |t - ρ|) (u t - u ρ) := hlu t htB ρ hjpu
          have h2 : EnvBound q0 (L * |ρ - t'|) (wp ρ - wp t') := hlp ρ hjp t' htC'
          rw [hmp] at h2
          refine (envBound_sub_trans h1 h2).mono (le_of_eq ?_)
          rw [abs_of_nonpos (by linarith : t - ρ ≤ 0),
            abs_of_nonpos (by linarith : ρ - t' ≤ 0),
            abs_of_nonpos (by linarith : t - t' ≤ 0)]
          ring
        · -- both in the right wing
          have htC : t ∈ Set.Icc ρ (ρ + r) := ⟨hC, by linarith [ht.2]⟩
          rw [hvp t htC, hvp t' htC']
          exact hlp t htC t' htC'
  refine ⟨?_, ?_, ?_⟩
  · -- `henv`
    intro t ht
    rw [window_zero] at ht
    rcases stitch_mem_cases ht with h | h | h
    · rw [hvm t h]
      exact hm.henv t (hMm t h)
    · rw [hvu t h]
      exact hu.henv t (hMu t h)
    · rw [hvp t h]
      exact hp.henv t (hMp t h)
  · -- `hlip`
    intro t ht t' ht'
    rw [window_zero] at ht ht'
    rcases le_total t t' with hle | hle
    · exact key t ht t' ht' hle
    · have h := key t' ht' t ht hle
      rw [abs_sub_comm t' t] at h
      exact envBound_sub_symm h
  · -- `hfib`
    intro t ht
    rw [window_zero] at ht
    rcases stitch_mem_cases ht with h | h | h
    · rw [hvm t h]
      exact hm.hfib t (hMm t h)
    · rw [hvu t h]
      exact hu.hfib t (hMu t h)
    · rw [hvp t h]
      exact hp.hfib t (hMp t h)

/-! ## Item C4 — the Duhamel identity survives the stitch -/

/-- **The stitched field solves the Duhamel equation from `0` on the whole long interval.**

Three cases, one per piece.

* **Middle** (`t ∈ [−ρ, ρ]`). The stitched field *is* `u` there, and the integrand agrees with
  `u`'s on `Set.uIcc 0 t ⊆ [−ρ, ρ]`, so this is `hduh_u` verbatim.
* **Right** (`t ∈ [ρ, ρ + r]`). `hduh_p` is based at `ρ`, not at `0`. Compose it with `hduh_u` at
  the junction `ρ` and join `∫_0^ρ` to `∫_ρ^t` by `Limit.regProfileRhsZero_integral_split`. Both
  integrands are replaced by the stitched field's on the **closed** intervals `[0, ρ]` and
  `[ρ, t]` (`intervalIntegral.integral_congr`), which is legitimate exactly because
  `Limit.stitch_eq_right` holds at the junction too.
* **Left** (`t ∈ [−(ρ + r), −ρ]`). The mirror image at `−ρ`.

Integrability of the stitched integrand on every sub-interval comes from item 20 applied to the
stitched class of `Limit.regIterZero_stitch`, transported by `IntervalIntegrable.mono_set`.

Interval and regime: `0 ≤ ρ`, `0 ≤ r`, every `0 < ε`, every `0 ≤ q0`, every `d`.

Faithfulness: exact — `eq:P10-D-duhamel` for the stitched field, at `α = 0`, on
`[−(ρ + r), ρ + r]`. -/
theorem duhamel_stitch {ε q0 S L ρ r : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {c_in : MixedCoeffField d d} {u wm wp : ℝ → MixedCoeffField d d}
    (hu : RegIterZero q0 S L 0 ρ u) (hm : RegIterZero q0 S L (-ρ) r wm)
    (hp : RegIterZero q0 S L ρ r wp) (hmp : wp ρ = u ρ) (hmm : wm (-ρ) = u (-ρ))
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hduh_u : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      u t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (u s) k η)
    (hduh_p : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      wp t k η = u ρ k η + ∫ s in ρ..t, regProfileRhsZero ε W f0 s (wp s) k η)
    (hduh_m : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      wm t k η = u (-ρ) k η + ∫ s in (-ρ)..t, regProfileRhsZero ε W f0 s (wm s) k η) :
    ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      stitch u wm wp ρ t k η
        = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η := by
  have hρr : (0 : ℝ) ≤ ρ + r := by linarith
  have hv : RegIterZero q0 S L 0 (ρ + r) (stitch u wm wp ρ) :=
    regIterZero_stitch hu hm hp hmp hmm hρ hr
  have huIcc : Set.uIcc (-(ρ + r)) (ρ + r) = Set.Icc (-(ρ + r)) (ρ + r) :=
    Set.uIcc_of_le (by linarith)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, hρ⟩
  intro t ht k η
  -- integrability of the stitched integrand between any two times of the long interval
  have hR : ∀ a ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ b ∈ Set.Icc (-(ρ + r)) (ρ + r),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η)
        volume a b := by
    intro a ha b hb
    have h1 := intervalIntegrable_regProfileRhsZero (t := -(ρ + r)) hε hq0 hρr W hv hf0cont k η
      (by rw [window_zero]; exact ⟨le_refl _, by linarith⟩)
    have h2 := intervalIntegrable_regProfileRhsZero (t := ρ + r) hε hq0 hρr W hv hf0cont k η
      (by rw [window_zero]; exact ⟨by linarith, le_refl _⟩)
    have hbig : IntervalIntegrable
        (fun s => regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η)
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
    rw [stitch_eq_left hρ hmm hL, hduh_m t hL k η, hduh_u (-ρ) ⟨le_refl _, by linarith⟩ k η]
    have e1 : (∫ s in (0 : ℝ)..(-ρ), regProfileRhsZero ε W f0 s (u s) k η)
        = ∫ s in (0 : ℝ)..(-ρ), regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-ρ) ρ :=
        Set.uIcc_subset_Icc hmem0 ⟨le_refl _, by linarith⟩ hs
      change regProfileRhsZero ε W f0 s (u s) k η
          = regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η
      rw [stitch_eq_mid (u := u) (wm := wm) (wp := wp) hsm]
    have e2 : (∫ s in (-ρ)..t, regProfileRhsZero ε W f0 s (wm s) k η)
        = ∫ s in (-ρ)..t, regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-(ρ + r)) (-ρ) :=
        Set.uIcc_subset_Icc ⟨by linarith, le_refl _⟩ hL hs
      change regProfileRhsZero ε W f0 s (wm s) k η
          = regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η
      rw [stitch_eq_left (u := u) (wp := wp) (r := r) hρ hmm hsm]
    rw [e1, e2, add_assoc,
      regProfileRhsZero_integral_split k η (hR 0 h0 (-ρ) hmm') (hR (-ρ) hmm' t htbig)]
  · -- the middle
    rw [stitch_eq_mid hM, hduh_u t hM k η]
    have e1 : (∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (u s) k η)
        = ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-ρ) ρ := Set.uIcc_subset_Icc hmem0 hM hs
      change regProfileRhsZero ε W f0 s (u s) k η
          = regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η
      rw [stitch_eq_mid (u := u) (wm := wm) (wp := wp) hsm]
    rw [e1]
  · -- the right wing
    have hmp' : ρ ∈ Set.Icc (-(ρ + r)) (ρ + r) := ⟨by linarith, by linarith⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (-(ρ + r)) (ρ + r) := ⟨by linarith, by linarith⟩
    have htbig : t ∈ Set.Icc (-(ρ + r)) (ρ + r) := ht
    rw [stitch_eq_right hρ hmp hRt, hduh_p t hRt k η, hduh_u ρ ⟨by linarith, le_refl _⟩ k η]
    have e1 : (∫ s in (0 : ℝ)..ρ, regProfileRhsZero ε W f0 s (u s) k η)
        = ∫ s in (0 : ℝ)..ρ, regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc (-ρ) ρ :=
        Set.uIcc_subset_Icc hmem0 ⟨by linarith, le_refl _⟩ hs
      change regProfileRhsZero ε W f0 s (u s) k η
          = regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η
      rw [stitch_eq_mid (u := u) (wm := wm) (wp := wp) hsm]
    have e2 : (∫ s in ρ..t, regProfileRhsZero ε W f0 s (wp s) k η)
        = ∫ s in ρ..t, regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η := by
      refine intervalIntegral.integral_congr ?_
      intro s hs
      have hsm : s ∈ Set.Icc ρ (ρ + r) :=
        Set.uIcc_subset_Icc ⟨le_refl _, by linarith⟩ hRt hs
      change regProfileRhsZero ε W f0 s (wp s) k η
          = regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η
      rw [stitch_eq_right (u := u) (wm := wm) (r := r) hρ hmp hsm]
    rw [e1, e2, add_assoc,
      regProfileRhsZero_integral_split k η (hR 0 h0 ρ hmp') (hR ρ hmp' t htbig)]

/-! ## Item C5 — one extension step -/

/-- **One step of the continuation induction.**

From a Duhamel-from-`0` solution `u` on `[−ρ, ρ]` inside the ball of radius `B + 1`, produce a
solution `v` on the **longer** interval `[−(ρ + r), ρ + r]` that extends `u` and again obeys the
barrier `B`.

The construction is: run the base-time-general local theory
(`Limit.regIterZero_picardLimitZero`, `Limit.picardLimitZero_base_time`,
`Limit.picardLimitZero_duhamel`) at base times `±ρ` with data `u (±ρ)`, then stitch
(`Limit.regIterZero_stitch`, `Limit.duhamel_stitch`).

**The barrier is used twice, and both uses are essential.**

1. On `u`, to know `EnvBound q0 B (u (±ρ))` — the step family `hstep` only supplies a
   `Limit.PicardSetup` at data inside the barrier, so the wings cannot be started without it.
2. On the *stitched* field `v`, to pull its envelope from the ball radius `B + 1` back down to
   `B`. Without this the next step would have to start from a datum of radius `B + 1`, then
   `B + 2`, and the induction would not close.

The second use is the only place where the barrier's quantification over **all** Duhamel-from-`0`
solutions with the datum `c_in` — rather than over the constructed one — is consumed, and it is
why that quantification is not circular.

⚠ **`hbarrier` additionally asks its `w` to have continuous velocity fibres, an interval-integrable
right-hand side, and an a-priori envelope bound on the window with some constant** (GATE P20-C
branches (C-i) and (C-i′)). Both applications supply all three conjuncts for free from a
`Limit.RegIterZero` class already in hand — `hclass` at the first use, `Limit.regIterZero_stitch`'s
output at the second — via `RegIterZero.hfib`, `Limit.intervalIntegrable_regProfileRhsZero` and
`RegIterZero.henv` (at `S := B + 1`). Restricting the quantifier weakens the hypothesis and
therefore strengthens this theorem (`DEC-P20-barrier-regularity-hypotheses`,
`DEC-P20-barrier-local-boundedness`).

⚠ **`hbarrier` is asked for only at horizons `σ ≤ T`** (GATE P20-A branch (A-i)). Both uses are at
`σ ∈ {ρ, ρ + r}`, and `ρ + r ≤ T`, so nothing is lost; what is gained is that the single real `B`
is now read as the value at `T` of a horizon-graded `B : ℝ → ℝ`, and the restricted hypothesis
follows from the graded barrier by `Limit.EnvBound.mono` against `Monotone B`. The unrestricted
form asks for one constant at every horizon, which `prop:P00-continuation` does not prove
(`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

Interval and regime: `0 ≤ ρ`, `0 ≤ r`, `ρ + r ≤ T` (so that both wings' base points `±ρ` satisfy
`|±ρ| + r ≤ T`); every `d`, every `0 < ε`, every `0 ≤ q0`. The common Lipschitz constant of all
three pieces is `Limit.rhsEnvConst d hε q0 T C_W Sf0 (B + 1)`, evaluated at the **absolute**
horizon `T` and therefore independent of the base time.

Faithfulness: weaker: `α = 0` only (`DEC-P20-moment-construction`), and the a-priori bound of
`prop:P00-continuation` is a hypothesis (`hbarrier`) rather than a theorem
(`MATH-P20-apriori-barrier`). -/
theorem exists_duhamel_extend {ε q0 B Sf0 C_W gamma T r ρ : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hr : 0 ≤ r) {W : LatticeVec d → ℂ} {f0 : (Fin d → ℕ) → MixedCoeffField d d}
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) {c_in : MixedCoeffField d d}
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
    (hρ : 0 ≤ ρ) (hρT : ρ + r ≤ T) {u : ℝ → MixedCoeffField d d}
    (hclass : RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) 0 ρ u)
    (hduh : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      u t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (u s) k η) :
    ∃ v : ℝ → MixedCoeffField d d,
      (∀ t ∈ Set.Icc (-ρ) ρ, v t = u t)
        ∧ RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) 0 (ρ + r) v
        ∧ (∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), EnvBound q0 B (v t))
        ∧ ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            v t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (v s) k η := by
  -- the two regularity conjuncts GATE P20-C branch (C-i) adds, for the incoming solution `u`
  have hucont : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ k : LatticeVec d, Continuous (u t k) :=
    fun t ht k => hclass.hfib t (by rw [window_zero]; exact ht) k
  have huint : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (u s) k η) volume 0 t :=
    fun t ht k η => intervalIntegrable_regProfileRhsZero hε hq0 hρ W hclass hf0cont k η
      (by rw [window_zero]; exact ht)
  -- the a-priori local envelope bound GATE P20-C branch (C-i′) adds: the class's own `henv`
  have huenv : ∃ S : ℝ, ∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 S (u t) :=
    ⟨B + 1, fun t ht => hclass.henv t (by rw [window_zero]; exact ht)⟩
  -- FIRST use of the barrier: the junction data lie inside the barrier
  have hub : ∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 B (u t) :=
    hbarrier ρ u hρ (by linarith) hucont huint huenv hduh
  have hjp : ρ ∈ Set.Icc (-ρ) ρ := ⟨by linarith, le_refl _⟩
  have hjm : (-ρ) ∈ Set.Icc (-ρ) ρ := ⟨le_refl _, by linarith⟩
  have hcontp : ∀ m : LatticeVec d, Continuous (u ρ m) :=
    hclass.hfib ρ (by rw [window_zero]; exact hjp)
  have hcontm : ∀ m : LatticeVec d, Continuous (u (-ρ) m) :=
    hclass.hfib (-ρ) (by rw [window_zero]; exact hjm)
  -- the two wings' setups, at the base points `±ρ`
  have hwinp : |ρ| + r ≤ T := by rw [abs_of_nonneg hρ]; linarith
  have hwinm : |(-ρ)| + r ≤ T := by rw [abs_neg, abs_of_nonneg hρ]; linarith
  set Pp := hstep ρ hwinp (u ρ) (hub ρ hjp) hcontp with hPp
  set Pm := hstep (-ρ) hwinm (u (-ρ)) (hub (-ρ) hjm) hcontm with hPm
  set wp : ℝ → MixedCoeffField d d := picardLimitZero ε W f0 ρ (u ρ) with hwp
  set wm : ℝ → MixedCoeffField d d := picardLimitZero ε W f0 (-ρ) (u (-ρ)) with hwm
  -- the wings' Lipschitz constants are the common absolute-horizon constant
  have hbcp : Pp.ballConst = rhsEnvConst d hε q0 T C_W Sf0 (B + 1) := rfl
  have hbcm : Pm.ballConst = rhsEnvConst d hε q0 T C_W Sf0 (B + 1) := rfl
  have hclp : RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) ρ r wp := by
    have h := regIterZero_picardLimitZero Pp
    rwa [hbcp] at h
  have hclm : RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) (-ρ) r wm := by
    have h := regIterZero_picardLimitZero Pm
    rwa [hbcm] at h
  have hmp : wp ρ = u ρ := picardLimitZero_base_time Pp
  have hmm : wm (-ρ) = u (-ρ) := picardLimitZero_base_time Pm
  -- the wings' Duhamel identities, based at `±ρ`
  have hduh_p : ∀ t ∈ Set.Icc ρ (ρ + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      wp t k η = u ρ k η + ∫ s in ρ..t, regProfileRhsZero ε W f0 s (wp s) k η := by
    intro t ht k η
    exact picardLimitZero_duhamel Pp ⟨by linarith [ht.1], ht.2⟩ k η
  have hduh_m : ∀ t ∈ Set.Icc (-(ρ + r)) (-ρ), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      wm t k η = u (-ρ) k η + ∫ s in (-ρ)..t, regProfileRhsZero ε W f0 s (wm s) k η := by
    intro t ht k η
    exact picardLimitZero_duhamel Pm ⟨by linarith [ht.1], by linarith [ht.2]⟩ k η
  -- the stitched field, its class, and its Duhamel identity
  have hρr : (0 : ℝ) ≤ ρ + r := by linarith
  have hvclass : RegIterZero q0 (B + 1) (rhsEnvConst d hε q0 T C_W Sf0 (B + 1)) 0 (ρ + r)
      (stitch u wm wp ρ) := regIterZero_stitch hclass hclm hclp hmp hmm hρ hr
  have hvduh : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      stitch u wm wp ρ t k η
        = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η :=
    duhamel_stitch hε hq0 hf0cont hclass hclm hclp hmp hmm hρ hr hduh hduh_p hduh_m
  -- the same two regularity conjuncts for the stitched field, from its own class
  have hvcont : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ k : LatticeVec d,
      Continuous (stitch u wm wp ρ t k) :=
    fun t ht k => hvclass.hfib t (by rw [window_zero]; exact ht) k
  have hvint : ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (stitch u wm wp ρ s) k η)
        volume 0 t :=
    fun t ht k η => intervalIntegrable_regProfileRhsZero hε hq0 hρr W hvclass hf0cont k η
      (by rw [window_zero]; exact ht)
  have hvenv : ∃ S : ℝ, ∀ t ∈ Set.Icc (-(ρ + r)) (ρ + r), EnvBound q0 S (stitch u wm wp ρ t) :=
    ⟨B + 1, fun t ht => hvclass.henv t (by rw [window_zero]; exact ht)⟩
  refine ⟨stitch u wm wp ρ, fun t ht => stitch_eq_mid ht, hvclass, ?_, hvduh⟩
  -- SECOND use of the barrier: the ball radius `B + 1` is pulled back down to `B`
  exact hbarrier (ρ + r) (stitch u wm wp ρ) hρr hρT hvcont hvint hvenv hvduh

end

end Limit

end LandauDamping
