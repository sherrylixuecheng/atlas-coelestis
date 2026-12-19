import LandauDamping.Limit.Existence.Barrier.GradedClosure

/-!
# P20 graded barrier — the time modulus of a graded solution, and its consequence

`_formalization/p20_apriori_barrier.blueprint.md` §10, item 19. Two statements, and between them
they are the *regularity in time* the graded Grönwall of
`Limit/Existence/Barrier/GradedGrowth.lean` needs: a uniform time-Lipschitz bound on every velocity
moment, and the continuity in time of `Limit.envSupOrder` that follows from it.

## The graded `hlip`, built without a class

Order `0` gets its time modulus from a `Limit.RegIterZero` membership
(`Limit.regIterZero_of_duhamel`), and the graded hierarchy has `Limit.RegIterHi.hlip` — but the
barrier **cannot build either class**: it quantifies over an arbitrary `w` carrying only the four
`hbarrierHi` conjuncts, and a `Limit.RegIterHi` additionally needs a `Limit.PicardSetupHi`'s radius,
base time and budget. So the one field that is actually spent is supplied directly, exactly as
`Limit.regIterZero_of_duhamel` does at order `0`.

The mechanism is the Duhamel identity read as an increment. Subtracting it at `t'` from it at `t`
cancels the datum and leaves

    momentOf w t β − momentOf w t' β  =  ∫_{t'}^{t} R_ε[f⁰](s, momentOf w s)_β ds ,

whose integrand carries the **uniform** envelope of `Limit.envBound_regProfileRhs_of_graded`
(blueprint item 16), and `Limit.envBound_intervalIntegral_sub` — the pointwise substitute for
Minkowski's integral inequality — converts that into `L(|β|)·|t − t'|` with

    L  =  Limit.rhsMomentBound d hε q₀ σ C_W (monoHull S 0) S_{f⁰} (monoHull S) .

## Why `Limit.monoHull` is not decoration

Item 16 needs its budget `Sh` to be **monotone**, **nonnegative** and **`≥ 1` at order `0`**. GATE
P20-C branch (C-i′)'s a-priori local envelope hands `hbarrierHi` an arbitrary `S : ℕ → ℝ` with none
of the three. `Limit.monoHull S = 1 + ∑_{j ≤ ·} |S j|` supplies all three and dominates `S`, which
is all that is asked of it; the resulting Lipschitz constant is larger than the sharp one and
nothing downstream cares, because it is spent only on continuity and on an `ε`-argument.

## The consequence: a continuous unknown for the Grönwall

`Limit.envSupOrder q₀ n (momentOf w ·)` is the graded Grönwall's unknown, and
`Limit.le_mul_exp_of_integral_le` asks it for `ContinuousOn` — no differentiability, which is the
whole point, since a supremum over `(β, k, η)` has none. `Limit.envSupOrder_le_add_of_sub` turns the
uniform modulus above into a two-sided Lipschitz estimate on that supremum, and
`LipschitzOnWith.of_dist_le_mul` finishes. This is `Limit/Existence/Barrier/EnvGrowth.lean`'s
`hYlip`/`hYcont` block one grading up, with `Limit.envSup` replaced by `Limit.envSupOrder`.

⚠ **`Limit.envSupOrder_le_add_of_sub` carries a `0 ≤ D` hypothesis** (the `d = 0` correction
recorded on `Limit/Existence/Barrier/OrderSup.lean`), so the Lipschitz constant's nonnegativity is
needed explicitly here and is supplied by `Limit.rhsMomentBound_nonneg`.

## Interval and regime

The **closed two-sided** window `[−σ, σ]` about the base time `0`, with `0 ≤ σ`; every `d`, every
`0 < ε`, every `0 ≤ q₀`, every `W` with `C_W > 0` and `γ ≥ 1`. The horizon slot of every constant is
the **absolute** `σ`, reached from window membership by `abs_le`. Unlike order `0`'s modulus, which
goes through `Limit.envBound_mixedCoeffL2` and therefore needs `q₀ > d`, nothing here needs the
threshold: item 16 is a pure envelope estimate. Nothing here is restricted to the open window
either — the estimate is an integral bound, not a derivative.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`. Both statements are bridges of the
formalization — the time-regularity a solution of `prop:P00-continuation`'s integral equation has by
virtue of being one — and carry no label of their own.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 19a — the graded time modulus -/

/-- **Blueprint item 19 — a graded Duhamel solution with an a-priori graded envelope is uniformly
time-Lipschitz at every order**, with the constant of blueprint item 16 read at the monotone hull of
that envelope:

    ⟨k,η⟩^{q₀}‖momentOf w t β (k,η) − momentOf w t' β (k,η)‖  ≤  Bmom(|β|)·|t − t'| ,
    Bmom  =  Limit.rhsMomentBound d hε q₀ σ C_W (monoHull S 0) S_{f⁰} (monoHull S) .

This is `Limit.RegIterZero.hlip` and `Limit.RegIterHi.hlip` **without the class**: the barrier
quantifies over an arbitrary `w` and can build neither, so the single field that is spent
downstream is produced directly from the `hbarrierHi` conjuncts, exactly as
`Limit.regIterZero_of_duhamel` does at order `0`.

The proof is the Duhamel identity read as an increment — the datum cancels — followed by
`Limit.envBound_intervalIntegral_sub` against the uniform integrand envelope of
`Limit.envBound_regProfileRhs_of_graded`.

Interval and regime: the closed two-sided window `[−σ, σ]` with `0 ≤ σ`; every `0 ≤ q₀`, `C_W > 0`,
`γ ≥ 1`. **No `q₀ > d` threshold** — item 16 is a pure envelope estimate and never enters `L²`.

Faithfulness: exact (a bridge; no source label). -/
theorem envBound_momentOf_sub_of_duhamel {ε q0 σ C_W gamma : ℝ} {Sf0 S : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hσ : 0 ≤ σ) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (hf0mono : Monotone Sf0)
    (hf0env : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hSf0 : ∀ n, 0 ≤ Sf0 n) {w : ℝ → MixedCoeffField d d}
    (henv : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
      EnvBound q0 (S (∑ i, β i)) (momentOf w t β))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhs ε W f0 s (momentOf w s) β k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf w t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η) :
    ∀ t ∈ Set.Icc (-σ) σ, ∀ t' ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
      EnvBound q0
        (rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) (∑ j, β j) * |t - t'|)
        (fun k η => momentOf w t β k η - momentOf w t' β k η) := by
  -- the a-priori envelope, replaced by its monotone hull: item 16 needs all three of `Monotone`,
  -- `0 ≤ ·` and `1 ≤ · 0`, and the `hbarrierHi` conjunct supplies none of them
  have hbudget : ∀ s ∈ Set.Icc (-σ) σ, ∀ γ : Fin d → ℕ,
      EnvBound q0 (monoHull S (∑ j, γ j)) (momentOf w s γ) := fun s hs γ =>
    (henv s hs γ).mono (le_monoHull S _)
  have hb0 : ∀ s ∈ Set.Icc (-σ) σ, EnvBound q0 (monoHull S 0) (momentOf w s 0) := by
    intro s hs
    have h := hbudget s hs 0
    rwa [MomentData.sum_zero_multiIndex d] at h
  -- the integrand's envelope, uniform over the whole window (blueprint item 16)
  have hFb : ∀ β : Fin d → ℕ, ∀ s ∈ Set.Icc (-σ) σ,
      EnvBound q0 (rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) (∑ j, β j))
        (regProfileRhs ε W f0 s (momentOf w s) β) := by
    intro β s hs
    have habs : |s| ≤ σ := abs_le.mpr ⟨hs.1, hs.2⟩
    exact envBound_regProfileRhs_of_graded (T := σ) (t := s) (Sh := monoHull S)
      hε hq0 hσ habs hCW hgam W hW hf0mono hf0env hSf0 (monoHull_nonneg S 0)
      (monoHull_monotone S) (monoHull_nonneg S) (one_le_monoHull S 0)
      (hbudget s hs) (hb0 s hs) β
  intro t ht t' ht' β k η
  have hsub : Set.uIoc t' t ⊆ Set.Icc (-σ) σ :=
    le_trans Set.Ioc_subset_Icc_self (Set.uIcc_subset_Icc ht' ht)
  have hincr := envBound_intervalIntegral_sub (t0 := (0 : ℝ))
    (F := fun s => regProfileRhs ε W f0 s (momentOf w s) β)
    (fun s hs => hFb β s (hsub hs)) k η (hint t ht β k η) (hint t' ht' β k η)
  -- the Duhamel identity read as an increment: the datum cancels
  have hval : momentOf w t β k η - momentOf w t' β k η
      = (∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η)
        - ∫ s in (0 : ℝ)..t', regProfileRhs ε W f0 s (momentOf w s) β k η := by
    rw [hduh t ht β k η, hduh t' ht' β k η]
    ring
  have hgoal : mixedBracket k η ^ q0 * ‖momentOf w t β k η - momentOf w t' β k η‖
      ≤ rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) (∑ j, β j) * |t - t'| := by
    rw [hval]
    exact hincr
  exact hgoal

/-! ## Item 19b — the Grönwall's unknown is continuous -/

/-- **Blueprint item 19 — the order-`n` envelope of a graded Duhamel solution is continuous in
time on the window.**

`Limit.le_mul_exp_of_integral_le` asks its unknown for `ContinuousOn` and nothing more — no
differentiability, which is the point: `Limit.envSupOrder q₀ n (momentOf w s)` is a supremum over
`(β, k, η)` and has none. `Limit.envSupOrder_le_add_of_sub` turns the uniform time modulus of
`Limit.envBound_momentOf_sub_of_duhamel` into a two-sided Lipschitz estimate for that supremum, and
`LipschitzOnWith.of_dist_le_mul` gives continuity.

Interval and regime: the closed two-sided window `[−σ, σ]` with `0 ≤ σ`; every `0 ≤ q₀`, `C_W > 0`,
`γ ≥ 1`, every order `n`. Degenerate `d = 0`, `n ≥ 1` is included and the function is constantly
`0` there.

Faithfulness: exact (a bridge; no source label). -/
theorem continuousOn_envSupOrder_momentOf {ε q0 σ C_W gamma : ℝ} {Sf0 S : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hσ : 0 ≤ σ) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (hf0mono : Monotone Sf0)
    (hf0env : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hSf0 : ∀ n, 0 ≤ Sf0 n) {w : ℝ → MixedCoeffField d d}
    (henv : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
      EnvBound q0 (S (∑ i, β i)) (momentOf w t β))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhs ε W f0 s (momentOf w s) β k η) volume 0 t)
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf w t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η)
    (n : ℕ) :
    ContinuousOn (fun s => envSupOrder q0 n (momentOf w s)) (Set.Icc (-σ) σ) := by
  have hL0 : (0 : ℝ) ≤ rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) n :=
    rhsMomentBound_nonneg d hε hσ hCW.le (monoHull_nonneg S 0) hSf0 (monoHull_nonneg S) n
  have hlip := envBound_momentOf_sub_of_duhamel hε hq0 hσ hCW hgam W hW (f_in := f_in)
    hf0mono hf0env hSf0 henv hint hduh
  have hYlip : ∀ t ∈ Set.Icc (-σ) σ, ∀ t' ∈ Set.Icc (-σ) σ,
      envSupOrder q0 n (momentOf w t)
        ≤ envSupOrder q0 n (momentOf w t')
          + rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) n * |t - t'| := by
    intro t ht t' ht'
    have hb : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 (S n) (momentOf w t β) := by
      intro β hβ
      have h := henv t ht β
      rwa [hβ] at h
    have hb' : ∀ β : Fin d → ℕ, ∑ j, β j = n → EnvBound q0 (S n) (momentOf w t' β) := by
      intro β hβ
      have h := henv t' ht' β
      rwa [hβ] at h
    have hD : ∀ β : Fin d → ℕ, ∑ j, β j = n →
        EnvBound q0 (rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) n * |t - t'|)
          (fun k η => momentOf w t β k η - momentOf w t' β k η) := by
      intro β hβ
      have h := hlip t ht t' ht' β
      rwa [hβ] at h
    exact envSupOrder_le_add_of_sub (mul_nonneg hL0 (abs_nonneg _)) hb hb' hD
  refine (LipschitzOnWith.of_dist_le_mul
    (K := Real.toNNReal (rhsMomentBound d hε q0 σ C_W (monoHull S 0) Sf0 (monoHull S) n))
    ?_).continuousOn
  intro x hx y hy
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq, Real.dist_eq]
  have h1 := hYlip x hx y hy
  have h2 := hYlip y hy x hx
  have h3 : |y - x| = |x - y| := abs_sub_comm y x
  rw [h3] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end

end Limit

end LandauDamping
