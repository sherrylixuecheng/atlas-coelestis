import LandauDamping.Limit.Existence.MomentEnvelope

/-!
# P20 Layer F — uniqueness in the envelope, and what continuation needs

Blueprint item 38. Two fields that satisfy the same Duhamel equation from the base time `t0` on the
window `[t0 − r, t0 + r]` and share an envelope bound are **equal**, with no Grönwall and no norm on
the carrier.

⚠ **Base-time generalization (P20a Part A), disclosed.** Both declarations were stated at base time
`0` on `[−T, T]`; each is now stated at an arbitrary base time `t0` on `[t0 − r, t0 + r]`, with the
Duhamel integral taken from `t0`. The bound variable `r` of `duhamel_unique`'s internal induction
was renamed `u` so that the new parameter `r` is not captured. Every landed statement is the present
one at `(t0, r, T) := (0, T, T)`, so no fidelity verdict changes.

## Why not Grönwall

`Limit.sqXlow_le_gronwallBound` is the landed Grönwall harness, and it is stated in
`Limit.xlowNorm`, which the constructed solution is not controlled in
(`MATH-P20-envelope-not-xlow`). The envelope is a `Prop`, so there is no "envelope distance"
function to run a differential inequality on — `⨆` would take Mathlib's junk value on an
unbounded family.

**The contraction supplies uniqueness directly instead.** If the difference admits *any*
envelope bound `D`, the Duhamel identity plus the Lipschitz estimate improves it to `θ·D` with
`θ = L(T)·r ≤ 1/2` — and hence, by induction, to `θⁿ·D` for every `n`. A quantity bounded by
`θⁿ·D` for all `n` is zero. No supremum is ever formed, and the argument is finite at each
step.

This is the mechanism that makes gluing well-defined, which is what a continuation argument needs
(blueprint item 48).

## Interval and regime

Every `d`, every real base time `t0`, every setup satisfying `Limit.PicardSetup`. Both fields are
required to satisfy the Duhamel equation on the **two-sided** window, matching the construction.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-local` — whose conclusion asserts
a *unique* maximal solution, and whose uniqueness half this module supplies at `α = 0` in the
envelope.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

variable {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
  {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}

/-- **One step of the uniqueness iteration.** If the difference of two Duhamel solutions is
envelope-bounded by `D` on the whole window, then it is envelope-bounded by `θ·D`, where
`θ = L(T)·r` is the setup's contraction ratio.

Faithfulness: exact. -/
theorem envBound_diff_step (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in)
    {c c' : ℝ → MixedCoeffField d d}
    (henv : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c t))
    (henv' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c' t))
    (hfib : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d,
      AEStronglyMeasurable (c t k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfib' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' t k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume t0 t)
    (hint' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c' s) k η) volume t0 t)
    (hduh : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c t k η = c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η)
    (hduh' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c' t k η = c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c' s) k η)
    {D : ℝ} (hD : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 D (c t - c' t)) :
    ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 (P.theta * D) (c t - c' t) := by
  intro t ht k η
  have helap : |t - t0| ≤ r := abs_sub_base_le_of_mem_window ht
  -- the integrand's Lipschitz envelope, uniformly on the window
  have hGb : ∀ s ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 (P.lipConst * D)
      (fun m ξ => regProfileRhsZero ε W f0 s (c s) m ξ
        - regProfileRhsZero ε W f0 s (c' s) m ξ) := by
    intro s hs m ξ
    rw [PicardSetup.lipConst]
    exact envBound_regProfileRhsZero_sub P.hε P.hq0 (P.abs_le_of_mem hs) P.hSf0 P.hCW
      P.hgam W P.hW P.hf0 (henv s hs) (henv' s hs) (hD s hs)
      (fun m' => hfib s hs m') (fun m' => hfib' s hs m') m ξ
  -- the difference of the two Duhamel formulas is the integral of the difference
  have hval : (c t - c' t) k η
      = ∫ s in t0..t, (regProfileRhsZero ε W f0 s (c s) k η
          - regProfileRhsZero ε W f0 s (c' s) k η) := by
    have h1 : (c t - c' t) k η = c t k η - c' t k η := rfl
    rw [h1, hduh t ht k η, hduh' t ht k η,
      intervalIntegral.integral_sub (hint t ht k η) (hint' t ht k η)]
    ring
  rw [hval]
  have hstep := envBound_intervalIntegral
    (F := fun s => fun m ξ => regProfileRhsZero ε W f0 s (c s) m ξ
      - regProfileRhsZero ε W f0 s (c' s) m ξ)
    (fun s hs => hGb s (uIoc_subset_window P.hr ht hs)) k η
  refine le_trans hstep ?_
  have hD0 : (0 : ℝ) ≤ P.lipConst * D := by
    have h1 := P.lipConst_nonneg
    have h2 : (0 : ℝ) ≤ D := (hD t0 P.base_mem).nonneg
    positivity
  have hmono : P.lipConst * D * |t - t0| ≤ P.lipConst * D * r :=
    mul_le_mul_of_nonneg_left helap hD0
  refine le_trans hmono (le_of_eq ?_)
  rw [PicardSetup.theta]
  ring

/-- **Blueprint item 38 — uniqueness in the envelope.**

Two fields that satisfy the same Duhamel equation from `t0` on `[t0 − r, t0 + r]`, share the
envelope bound `S` of the setup, and have measurable velocity fibres, are **equal**.

`Limit.envBound_diff_step` iterated: the difference is bounded by `(S + S)·θⁿ` for every `n`, and
`θ ≤ 1/2`, so it is zero.

Faithfulness: exact at `α = 0` — the uniqueness half of `prop:P00-local`, on the bounded two-sided
window, in the envelope rather than in `X_*`. -/
theorem duhamel_unique (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in)
    {c c' : ℝ → MixedCoeffField d d}
    (henv : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c t))
    (henv' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0 S (c' t))
    (hfib : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d,
      AEStronglyMeasurable (c t k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfib' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' t k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume t0 t)
    (hint' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c' s) k η) volume t0 t)
    (hduh : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c t k η = c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η)
    (hduh' : ∀ t ∈ Set.Icc (t0 - r) (t0 + r), ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c' t k η = c_in k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c' s) k η)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    c t k η = c' t k η := by
  -- the geometric improvement, iterated
  have hiter : ∀ n : ℕ, ∀ u ∈ Set.Icc (t0 - r) (t0 + r),
      EnvBound q0 ((S + S) * P.theta ^ n) (c u - c' u) := by
    intro n
    induction n with
    | zero =>
        intro u hu
        have h := (henv u hu).sub (henv' u hu)
        simpa using h
    | succ n ih =>
        intro u hu
        have hstep := envBound_diff_step P henv henv' hfib hfib' hint hint' hduh hduh' ih u hu
        have heq : P.theta * ((S + S) * P.theta ^ n) = (S + S) * P.theta ^ (n + 1) := by
          rw [pow_succ]
          ring
        rw [← heq]
        exact hstep
  -- a quantity bounded by a null geometric sequence is zero
  have hbd : ∀ n : ℕ, ‖c t k η - c' t k η‖ ≤ (S + S) * P.theta ^ n := by
    intro n
    have h := (hiter n t ht).norm_le P.hq0 k η
    have hval : (c t - c' t) k η = c t k η - c' t k η := rfl
    rwa [hval] at h
  have hlim : Filter.Tendsto (fun n : ℕ => (S + S) * P.theta ^ n) Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun n : ℕ => P.theta ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one P.theta_nonneg P.theta_lt_one
    simpa using hp.const_mul (S + S)
  have hzero : ‖c t k η - c' t k η‖ ≤ 0 := ge_of_tendsto' hlim hbd
  have h0 : c t k η - c' t k η = 0 := by
    rw [← norm_eq_zero]
    exact le_antisymm hzero (norm_nonneg _)
  exact sub_eq_zero.mp h0

/-! ## Chained uniqueness on a long interval

`Limit.duhamel_unique` compares two solutions on **one** window, and its contraction ratio
`θ = L(T)·r` must be `≤ 1/2`, so it says nothing on an interval longer than one step. Restarting the
comparison at a moving base point removes that restriction entirely: the two declarations below
propagate agreement window by window, out to an **arbitrary** radius `ρ`, using only the
base-point-uniform step family of `Limit.exists_picardSetup`.

This is what base-time generality buys on the uniqueness side, and it is what makes
`Limit.glue_coherent_of_unique` satisfiable — see `Limit/Existence/Glue.lean` and register entry
`MATH-P20a-global-headline-vacuous`. -/

variable {B ρ : ℝ}

/-- **One window of the chain.** If two Duhamel-from-`0` solutions on `[−ρ, ρ]` agree at a base
point `t0` of that interval, they agree on the whole window `[t0 − r', t0 + r']`, provided that
window still lies inside `[−ρ, ρ]` and `r'` is at most the uniform step length `r`.

Two things happen here that the base-`0` theory cannot do. The Duhamel identity is **re-based**:
splitting `∫_0^t = ∫_0^{t0} + ∫_{t0}^t` (`intervalIntegral.integral_interval_sub_left`) turns a
solution of the equation from `0` into a solution of the equation from `t0` with datum `c(t0)`. And
the setup is **re-centred**: `hstep` supplies a `Limit.PicardSetup` at base point `t0` with that
datum, shrunk to radius `r'` by `Limit.PicardSetup.mono_radius`.

Faithfulness: exact at `α = 0` (a propagation step; no source label). -/
theorem duhamel_unique_window_of_base
    (hstep : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
      (∀ m : LatticeVec d, Continuous (u_in m)) →
        PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hρT : ρ + r ≤ T) {c c' : ℝ → MixedCoeffField d d}
    (henv : ∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 B (c t))
    (henv' : ∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 B (c' t))
    (hcont : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ k : LatticeVec d, Continuous (c t k))
    (hcont' : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ k : LatticeVec d, Continuous (c' t k))
    (hint : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume 0 t)
    (hint' : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c' s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c s) k η)
    (hduh' : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c' t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c' s) k η)
    {t0 : ℝ} (ht0 : |t0| ≤ ρ)
    (hbase : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c t0 k η = c' t0 k η)
    {r' : ℝ} (hr' : 0 ≤ r') (hr'r : r' ≤ r)
    (hsub : Set.Icc (t0 - r') (t0 + r') ⊆ Set.Icc (-ρ) ρ) :
    ∀ t ∈ Set.Icc (t0 - r') (t0 + r'),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c t k η = c' t k η := by
  have hmem : t0 ∈ Set.Icc (-ρ) ρ := abs_le.mp ht0
  have hwin : |t0| + r ≤ T := by linarith
  have P : PicardSetup d ε q0 t0 r' T B Sf0 (B + 1) C_W gamma W f0 (c t0) :=
    (hstep t0 hwin (c t0) (henv t0 hmem) (hcont t0 hmem)).mono_radius hr' hr'r
  have hB1 : B ≤ B + 1 := by linarith
  -- the class data, transported to the window and widened to the ball radius `B + 1`
  have henvW : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'), EnvBound q0 (B + 1) (c t) :=
    fun t ht => (henv t (hsub ht)).mono hB1
  have henvW' : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'), EnvBound q0 (B + 1) (c' t) :=
    fun t ht => (henv' t (hsub ht)).mono hB1
  have hmeasW : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'), ∀ k : LatticeVec d,
      AEStronglyMeasurable (c t k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun t ht k => (hcont t (hsub ht) k).aestronglyMeasurable
  have hmeasW' : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'), ∀ k : LatticeVec d,
      AEStronglyMeasurable (c' t k) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun t ht k => (hcont' t (hsub ht) k).aestronglyMeasurable
  -- integrability, re-based at `t0`
  have hintW : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume t0 t :=
    fun t ht k η => ((hint t0 hmem k η).symm).trans (hint t (hsub ht) k η)
  have hintW' : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c' s) k η) volume t0 t :=
    fun t ht k η => ((hint' t0 hmem k η).symm).trans (hint' t (hsub ht) k η)
  -- the Duhamel identity, re-based at `t0`
  have hduhW : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c t k η = c t0 k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η := by
    intro t ht k η
    have h1 := hduh t (hsub ht) k η
    have h2 := hduh t0 hmem k η
    have hsplit : (∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c s) k η)
          - ∫ s in (0 : ℝ)..t0, regProfileRhsZero ε W f0 s (c s) k η
        = ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k η :=
      intervalIntegral.integral_interval_sub_left (hint t (hsub ht) k η) (hint t0 hmem k η)
    rw [h1, h2, ← hsplit]
    ring
  have hduhW' : ∀ t ∈ Set.Icc (t0 - r') (t0 + r'),
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        c' t k η = c t0 k η + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c' s) k η := by
    intro t ht k η
    have h1 := hduh' t (hsub ht) k η
    have h2 := hduh' t0 hmem k η
    have hsplit : (∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c' s) k η)
          - ∫ s in (0 : ℝ)..t0, regProfileRhsZero ε W f0 s (c' s) k η
        = ∫ s in t0..t, regProfileRhsZero ε W f0 s (c' s) k η :=
      intervalIntegral.integral_interval_sub_left (hint' t (hsub ht) k η) (hint' t0 hmem k η)
    rw [h1, hbase k η, h2, ← hsplit]
    ring
  intro t ht k η
  exact duhamel_unique P henvW henvW' hmeasW hmeasW' hintW hintW' hduhW hduhW' ht k η

/-- **Chained uniqueness: two Duhamel-from-`0` solutions on `[−ρ, ρ]` sharing a datum are equal,
with `ρ` unrestricted.**

The landed `Limit.duhamel_unique` needs `θ = L(T)·r ≤ 1/2`, so on a long interval it is vacuous —
`L(T)` grows with the horizon while the interval it must cover grows too. Here the interval is
covered by `⌈ρ/r⌉₊` windows of the **fixed** step length `r` supplied by
`Limit.exists_picardSetup` at the single absolute horizon `T`, and agreement is propagated from one
window to the next by `Limit.duhamel_unique_window_of_base`, alternately to the right of `+j·r` and
to the left of `−j·r`. The last window is shortened (`Limit.PicardSetup.mono_radius`) so that it
still fits inside `[−ρ, ρ]`.

Faithfulness: exact at `α = 0` — the uniqueness half of `prop:P00-local` on `[−ρ, ρ]` with `ρ`
**unrestricted**, in the envelope rather than in `X_*`. -/
theorem duhamel_unique_long (hr : 0 < r)
    (hstep : ∀ t0 : ℝ, |t0| + r ≤ T → ∀ u_in : MixedCoeffField d d, EnvBound q0 B u_in →
      (∀ m : LatticeVec d, Continuous (u_in m)) →
        PicardSetup d ε q0 t0 r T B Sf0 (B + 1) C_W gamma W f0 u_in)
    (hρ : 0 ≤ ρ) (hρT : ρ + r ≤ T) {c c' : ℝ → MixedCoeffField d d}
    (henv : ∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 B (c t))
    (henv' : ∀ t ∈ Set.Icc (-ρ) ρ, EnvBound q0 B (c' t))
    (hcont : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ k : LatticeVec d, Continuous (c t k))
    (hcont' : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ k : LatticeVec d, Continuous (c' t k))
    (hint : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c s) k η) volume 0 t)
    (hint' : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (c' s) k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c s) k η)
    (hduh' : ∀ t ∈ Set.Icc (-ρ) ρ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c' t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (c' s) k η) :
    ∀ t ∈ Set.Icc (-ρ) ρ,
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c t k η = c' t k η := by
  -- agreement out to radius `j·r`, by induction on the number of windows `j`
  have key : ∀ j : ℕ, ∀ t ∈ Set.Icc (-ρ) ρ, |t| ≤ (j : ℝ) * r →
      ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), c t k η = c' t k η := by
    intro j
    induction j with
    | zero =>
        intro t _ ht k η
        have hz : |t| ≤ 0 := by simpa using ht
        have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm hz (abs_nonneg t))
        subst ht0
        have hmem : (0 : ℝ) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, hρ⟩
        rw [hduh 0 hmem k η, hduh' 0 hmem k η, intervalIntegral.integral_same,
          intervalIntegral.integral_same]
    | succ j ih =>
        intro t htmem ht k η
        have habsρ : |t| ≤ ρ := abs_le.mpr ⟨htmem.1, htmem.2⟩
        rcases le_or_gt |t| ((j : ℝ) * r) with hsmall | hlarge
        · exact ih t htmem hsmall k η
        · -- `t` lies in the new annulus, so `j·r < ρ` and the restart point is strictly interior
          have hjr0 : (0 : ℝ) ≤ (j : ℝ) * r := by positivity
          have hjrρ : (j : ℝ) * r < ρ := lt_of_lt_of_le hlarge habsρ
          have ht' : |t| ≤ (j : ℝ) * r + r :=
            calc |t| ≤ ((j : ℝ) + 1) * r := by exact_mod_cast ht
              _ = (j : ℝ) * r + r := by ring
          have hr'0 : (0 : ℝ) ≤ min r (ρ - (j : ℝ) * r) := le_min hr.le (by linarith)
          have hr'r : min r (ρ - (j : ℝ) * r) ≤ r := min_le_left _ _
          have hr'ρ : min r (ρ - (j : ℝ) * r) ≤ ρ - (j : ℝ) * r := min_le_right _ _
          rcases le_or_gt 0 t with hts | hts
          · -- restart at `+j·r`
            have hta : (j : ℝ) * r < t := by rw [← abs_of_nonneg hts]; exact hlarge
            have h1 : t ≤ (j : ℝ) * r + r := by rw [← abs_of_nonneg hts]; exact ht'
            have htb : t - (j : ℝ) * r ≤ min r (ρ - (j : ℝ) * r) :=
              le_min (by linarith) (by linarith [htmem.2])
            have hsub : Set.Icc ((j : ℝ) * r - min r (ρ - (j : ℝ) * r))
                ((j : ℝ) * r + min r (ρ - (j : ℝ) * r)) ⊆ Set.Icc (-ρ) ρ := by
              intro s hs
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hamem : (j : ℝ) * r ∈ Set.Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
            have hbase : ∀ (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
                c ((j : ℝ) * r) m ξ = c' ((j : ℝ) * r) m ξ :=
              ih ((j : ℝ) * r) hamem (le_of_eq (abs_of_nonneg hjr0))
            have ht0abs : |(j : ℝ) * r| ≤ ρ := by
              rw [abs_of_nonneg hjr0]
              linarith
            have htw : t ∈ Set.Icc ((j : ℝ) * r - min r (ρ - (j : ℝ) * r))
                ((j : ℝ) * r + min r (ρ - (j : ℝ) * r)) := ⟨by linarith, by linarith⟩
            exact duhamel_unique_window_of_base hstep hρT henv henv' hcont hcont' hint hint'
              hduh hduh' ht0abs hbase hr'0 hr'r hsub t htw k η
          · -- restart at `−j·r`
            have hta : (j : ℝ) * r < -t := by rw [← abs_of_neg hts]; exact hlarge
            have h1 : -t ≤ (j : ℝ) * r + r := by rw [← abs_of_neg hts]; exact ht'
            have htb : -t - (j : ℝ) * r ≤ min r (ρ - (j : ℝ) * r) :=
              le_min (by linarith) (by linarith [htmem.1])
            have hsub : Set.Icc (-((j : ℝ) * r) - min r (ρ - (j : ℝ) * r))
                (-((j : ℝ) * r) + min r (ρ - (j : ℝ) * r)) ⊆ Set.Icc (-ρ) ρ := by
              intro s hs
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
            have hamem : -((j : ℝ) * r) ∈ Set.Icc (-ρ) ρ := ⟨by linarith, by linarith⟩
            have hbase : ∀ (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)),
                c (-((j : ℝ) * r)) m ξ = c' (-((j : ℝ) * r)) m ξ :=
              ih (-((j : ℝ) * r)) hamem
                (le_of_eq (by rw [abs_neg, abs_of_nonneg hjr0]))
            have ht0abs : |-((j : ℝ) * r)| ≤ ρ := by
              rw [abs_neg, abs_of_nonneg hjr0]
              linarith
            have htw : t ∈ Set.Icc (-((j : ℝ) * r) - min r (ρ - (j : ℝ) * r))
                (-((j : ℝ) * r) + min r (ρ - (j : ℝ) * r)) := ⟨by linarith, by linarith⟩
            exact duhamel_unique_window_of_base hstep hρT henv henv' hcont hcont' hint hint'
              hduh hduh' ht0abs hbase hr'0 hr'r hsub t htw k η
  -- `⌈ρ/r⌉₊` windows exhaust `[−ρ, ρ]`
  intro t ht k η
  refine key ⌈ρ / r⌉₊ t ht ?_ k η
  have hceil : ρ / r ≤ (⌈ρ / r⌉₊ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hr] at hceil
  exact le_trans (abs_le.mpr ⟨ht.1, ht.2⟩) hceil

end

end Limit

end LandauDamping
