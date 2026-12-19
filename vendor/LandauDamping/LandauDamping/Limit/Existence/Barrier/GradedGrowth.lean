import LandauDamping.Limit.Existence.Barrier.GradedLip

/-!
# P20 graded barrier — the per-order Grönwall and the induction over the total order

`_formalization/p20_apriori_barrier.blueprint.md` §10, item 21, `label:eq:P00-continuation` (the
graded form). One `Limit.le_mul_exp_of_integral_le` **per velocity-moment order**, run inside a
single induction on the total order whose hypothesis is quantified over all lower orders and all
times of the window at once. This is the blueprint's risk **R-H3**, and the module records exactly
what shape the induction had to take.

## The induction's shape, and the one correction to the blueprint

The blueprint prints the induction statement as

    ∀ β, ∑ j, β j = n → ∀ t ∈ [−σ, σ], EnvBound q₀ (B̂ σ n) (momentOf w t β)

— an induction on the total order at **exactly** `n`. That shape does not close, and the reason is
visible one line into the step: `Limit.envBound_regProfileRhs_affine` (item 18) asks for

    hlow : ∀ γ, ∑ j, γ j ≤ n → EnvBound q₀ (B̂ (∑ j, γ j)) (momentOf w u γ) ,

i.e. every order **strictly below** `n` as well as `n` itself, because the moment remainder
`β_j·c_{β−e_j}` inside `Limit.rhsMomentEnvConst` descends through `Limit.sepsMomentEnv`'s
`Finset.Iic` and reads the budget at every index `≤ β`. An `= n` hypothesis carries no information
at order `n − 1`, and `Limit.barrierHiConst_monotone` runs the wrong way to recover it (it gives
`B̂(n−1) ≤ B̂(n)`, not a bound *at* order `n − 1`). What is proved here instead is the
**cumulative** statement

    ∀ n, ∀ β, ∑ j, β j ≤ n → ∀ t ∈ [−σ, σ], EnvBound q₀ (B̂ σ (∑ j, β j)) (momentOf w t β) ,

which is the blueprint's own prose intent — *"an induction whose hypothesis is quantified over all
lower orders and all times of the window"* — and whose induction hypothesis **is** `hlow` verbatim.
The headline follows by instantiating it at `n := ∑ j, β j`. The correction is a Lean-encoding one:
no statement is weakened and no constant changes.

Everything the step needs sits **inside** it, as the blueprint required: the order-`(n+1)` unknown
`Y u = Limit.envSupOrder q₀ (n+1) (momentOf w u)`, its continuity, the affine closure, the forward
integral inequality, the backward one, and the two Grönwalls. Nothing is hoisted out, because every
one of those objects mentions `n`.

## Why there is no open-to-closed transfer here, unlike at order `0`

Order `0`'s `Limit.envBound_le_of_duhamel` runs its Grönwall on the **open** window and then spends
`Limit.envBound_of_envBound_interior` to reach `±σ`. It has to: its affine bound on the vector field
goes through `Limit.mixedL2Norm_le_of_duhamel` (item 9), whose conclusion is stated on
`Set.Ioo (-σ) σ` because it differentiates.

**The graded step has no such restriction and therefore no such step.** Item 18's estimate is a pure
envelope inequality with hypothesis `u ∈ Set.Icc (-σ) σ` — no derivative is taken above order `0` —
so the affine bound, both integral inequalities and both Grönwalls all live on the closed window
from the start. Blueprint item 20 (GATE P20-F branch (F-i), the in-place generalization of
`Limit.envBound_of_envBound_interior`) is therefore **not consumed here**; it was landed as the
approved branch and remains the order-`0` chain's own tool. Item 19's *other* half, the time
modulus, **is** spent — through `Limit.continuousOn_envSupOrder_momentOf`, which is what makes `Y`
continuous and hence integrable against.

The same fact is why this module's horizon hypothesis is `0 ≤ σ` where the blueprint prints
`0 < σ`: the strict inequality was there only to feed item 20, whose `σ = 0` case is genuinely
degenerate (an empty open window). Nothing here degenerates at `σ = 0` — the window is `{0}`, both
Grönwalls run at `ρ = 0`, and the estimate is the datum's own. Dropping an unused hypothesis
strengthens the statement and removes the special case blueprint item 22 was scheduled to write.

## What the Grönwall actually integrates

At order `n + 1` the differential inequality is

    Y(x)  ≤  S_in(n+1)  +  ∫₀^{|x|} ( a + b·Y )  ,
    a = Limit.barrierHiStep(n+1)·B̂(n) ,   b = Limit.rhsMomentTop(B₀) ,

**linear in the unknown with constant coefficients** — no smallness condition at any order or
horizon, and no quadratic self-interaction, because `Limit.regProfileRhs`'s field factor reads the
family only through `b 0`, which the order-`0` barrier has already pinned to `B₀`. That is
blueprint §10.1's verdict, and it is the whole reason the `L²`/cancellation layer of the order-`0`
packet is a one-time cost. `Limit.le_mul_exp_of_integral_le` closes it as
`(S_in(n+1) + a·σ)·exp(b·σ)`, which is the second `max` arm of `Limit.barrierHiConst_succ` on the
nose — `le_max_right` and nothing else.

The window is two-sided, so the Grönwall runs twice: forward on `[0, |t|]`, and on
`s ↦ Y(−s)` after `intervalIntegral.integral_comp_neg`. Both reflections sit **inside** the
induction step, as R-H3 required.

## Interval and regime

The closed two-sided window `[−σ, σ]` about the base time `0`, with `0 ≤ σ`; every `d`, every
`0 < ε`, every `q₀` with `(d : ℝ) < q₀` (`MATH-P20-barrier-q0-threshold`, inherited through item 17
and needed nowhere else in this file), every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ`
conjugate-symmetric. Every constant is at the **absolute** horizon `σ`.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `eq:P00-continuation` /
`prop:P00-continuation`, in the graded form: the continuation criterion at every velocity-moment
order rather than only at `β = 0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 21 — the graded barrier estimate -/

/-- **Blueprint item 21 / `eq:P00-continuation`, graded: a graded Duhamel solution that stays in the
envelope space on the window obeys the bi-graded barrier bound at every velocity-moment order, with
a constant fixed in advance from the parameters and the datum alone.**

    ∀ t ∈ [−σ, σ], ∀ β,   EnvBound q₀ (Limit.barrierHi … σ (∑ i, β i)) (momentOf w t β) .

The a-priori envelope `henv : ∃ S : ℕ → ℝ, …` is what makes the argument possible at all and,
because `S` occurs **nowhere** in `Limit.barrierHi`, what makes the result a genuine a-priori
estimate rather than a restatement of the hypothesis: any graded solution in the envelope space,
however large its own constants, is bounded by the same barrier.

**The proof, step by step.**
(i) Item 17 (`Limit.barrierHi_zeroth`) puts the zeroth moment inside `B₀ = Limit.barrierConst … σ`
on the whole closed window — the single place the order-`0` two-norm layer is spent.
(ii) The estimate is then a **cumulative** induction on the total order,
`∀ β, ∑ j, β j ≤ n → ∀ t ∈ [−σ, σ], EnvBound q₀ (B̂ (∑ j, β j)) (momentOf w t β)`; see the module
docstring for why the blueprint's `= n` shape does not close and this one does.
(iii) At the base, `∑ β = 0` forces `β = 0` and `B̂ 0 = max 1 B₀ ≥ B₀`.
(iv) At the step, `Y u = Limit.envSupOrder q₀ (n+1) (momentOf w u)` is the unknown; item 19b makes
it continuous, item 18 makes the Duhamel right-hand side `a + b·Y u` with `a`, `b` constants and
the induction hypothesis supplying every lower order, and the Duhamel identity read through
`intervalIntegral.norm_integral_le_of_norm_le` and supremised over the order gives
`Y ≤ S_in(n+1) + ∫₀ (a + b·Y)`.
(v) `Limit.le_mul_exp_of_integral_le` closes it — once forward, once after the reflection
`s ↦ −s` — at `(S_in(n+1) + a·σ)·exp(b·σ)`, which is `Limit.barrierHiConst_succ`'s second `max` arm
exactly.

**No smallness condition appears at any order or horizon**, and no open-to-closed transfer is
needed: unlike order `0`, the graded step never differentiates, so every inequality already holds on
the closed window.

Interval and regime: `Set.Icc (-σ) σ` with `0 ≤ σ` (see the module docstring on why not `0 < σ`);
every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `W` with `C_W > 0`, `γ ≥ 1` and `Ŵ`
conjugate-symmetric.

Faithfulness: **weaker, in five disclosed ways, four of them inherited: the constant is
horizon-graded (GATE P20-A branch (A-i)); the estimate is two-sided in time where the source states
`[0, T]`; it carries `Limit.barrierHi_zeroth`'s conjugate-symmetry hypotheses on `Ŵ`, on the
equilibrium and on the datum (`MATH-P08-Wreal`), the datum's `L²` size `N_in`, and `q₀ > d`
(`MATH-P20-barrier-q0-threshold`); and — the one that is new here — its order-`0` value is `max 1`
of the order-`0` barrier's, an artefact of `Limit.barrierHiConst`'s clamp
(`DEC-P20-graded-order0-clamp`).** -/
theorem envBound_momentOf_le_of_duhamel {ε q0 C_W gamma Nin σ : ℝ} {Sf0 Sin : ℕ → ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hσ : 0 ≤ σ) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    {w : ℝ → MixedCoeffField d d}
    (hsm : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : X d => w t k (xToEuclidean ζ)))
    (hint : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhs ε W f0 s (momentOf w s) β k η) volume 0 t)
    (henv : ∃ S : ℕ → ℝ, ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
      EnvBound q0 (S (∑ i, β i)) (momentOf w t β))
    (hduh : ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ, ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      momentOf w t β k η
        = f_in β k η + ∫ s in (0 : ℝ)..t, regProfileRhs ε W f0 s (momentOf w s) β k η) :
    ∀ t ∈ Set.Icc (-σ) σ, ∀ β : Fin d → ℕ,
      EnvBound q0 (barrierHi d hε q0 C_W gamma Nin Sf0 Sin σ (∑ i, β i)) (momentOf w t β) := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  obtain ⟨S, hS⟩ := henv
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg (f_in 0)) hNin
  set B0 : ℝ := barrierConst d hε q0 σ C_W gamma (Sf0 0) (Sin 0) Nin with hB0def
  have hB00 : (0 : ℝ) ≤ B0 :=
    barrierConst_nonneg d hε hσ hCW.le (D.sf0_nonneg 0) (D.sin_nonneg 0) hNin0
  set Bhi : ℕ → ℝ := barrierHiConst d hε q0 σ C_W B0 Sf0 Sin with hBhidef
  have hBmono : Monotone Bhi := barrierHiConst_monotone d hε q0 σ C_W B0 Sf0 Sin
  have hBnn : ∀ m, 0 ≤ Bhi m := barrierHiConst_nonneg d hε q0 σ C_W B0 Sf0 Sin
  have hBone : (1 : ℝ) ≤ Bhi 0 := one_le_barrierHiConst d hε q0 σ C_W B0 Sf0 Sin 0
  have hBzero_ge : B0 ≤ Bhi 0 := barrierHiConst_zero_ge d hε q0 σ C_W B0 Sf0 Sin
  -- the a-priori graded envelope, replaced by its monotone hull
  have hap : ∀ u ∈ Set.Icc (-σ) σ, ∀ γ : Fin d → ℕ,
      EnvBound q0 (monoHull S (∑ j, γ j)) (momentOf w u γ) := fun u hu γ =>
    (hS u hu γ).mono (le_monoHull S _)
  -- item 17: the order-`0` barrier, on the whole closed window
  have hb0 : ∀ u ∈ Set.Icc (-σ) σ, EnvBound q0 B0 (momentOf w u 0) := by
    have hzero := barrierHi_zeroth hε hd hCW hgam W hW hWconj D hf0conj hinconj hNin hσ hsm hint
      ⟨S, hS⟩ hduh
    intro u hu
    rw [momentOf_zero]
    exact hzero u hu
  have hmain : ∀ n : ℕ, ∀ β : Fin d → ℕ, ∑ j, β j ≤ n →
      ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 (Bhi (∑ j, β j)) (momentOf w t β) := by
    intro n
    induction n with
    | zero =>
        intro β hβ t ht
        have hβ0 : ∑ j, β j = 0 := Nat.le_zero.mp hβ
        have hβeq : β = 0 := by
          funext j
          have hj := (Finset.sum_eq_zero_iff (s := (Finset.univ : Finset (Fin d)))
            (f := β)).mp hβ0 j (Finset.mem_univ j)
          simpa using hj
        subst hβeq
        rw [MomentData.sum_zero_multiIndex d]
        exact (hb0 t ht).mono hBzero_ge
    | succ n ih =>
        -- the induction hypothesis, at every time of the window and every order `≤ n` at once
        have hlow : ∀ u ∈ Set.Icc (-σ) σ, ∀ γ : Fin d → ℕ, ∑ j, γ j ≤ n →
            EnvBound q0 (Bhi (∑ j, γ j)) (momentOf w u γ) := fun u hu γ hγ => ih γ hγ u hu
        -- the Grönwall's unknown: the envelope of the whole order `n + 1`, as a real number
        set Y : ℝ → ℝ := fun u => envSupOrder q0 (n + 1) (momentOf w u) with hYdef
        have hapOrder : ∀ u ∈ Set.Icc (-σ) σ, ∀ γ : Fin d → ℕ, ∑ j, γ j = n + 1 →
            EnvBound q0 (monoHull S (n + 1)) (momentOf w u γ) := by
          intro u hu γ hγ
          have h := hap u hu γ
          rwa [hγ] at h
        have hYnn : ∀ u ∈ Set.Icc (-σ) σ, 0 ≤ Y u := fun u hu =>
          envSupOrder_nonneg (hapOrder u hu)
        have hYenv : ∀ u ∈ Set.Icc (-σ) σ, ∀ γ : Fin d → ℕ, ∑ j, γ j = n + 1 →
            EnvBound q0 (Y u) (momentOf w u γ) := fun u hu γ hγ =>
          envBound_envSupOrder (hapOrder u hu) γ hγ
        -- item 19b: the unknown is continuous, which is all the scalar Grönwall asks of it
        have hYcont : ContinuousOn Y (Set.Icc (-σ) σ) :=
          continuousOn_envSupOrder_momentOf hε hq0 hσ hCW hgam W hW (f_in := f_in)
            D.hf0mono D.hf0env D.sf0_nonneg hS hint hduh (n + 1)
        -- the two coefficients of the order-`(n+1)` differential inequality, both constants
        set aa : ℝ := barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1) * Bhi n with haadef
        set bb : ℝ := rhsMomentTop d hε q0 σ C_W B0 with hbbdef
        have haa0 : (0 : ℝ) ≤ aa :=
          mul_nonneg (barrierHiStep_nonneg d hε hσ hCW.le hB00 D.sf0_nonneg (n + 1)) (hBnn n)
        have hbb0 : (0 : ℝ) ≤ bb := rhsMomentTop_nonneg d hε hσ hCW.le hB00
        -- item 18: the closure at order `n + 1`, affine in `Y` with constant coefficients
        have hrhs : ∀ u ∈ Set.Icc (-σ) σ, ∀ γ : Fin d → ℕ, ∑ j, γ j = n + 1 →
            EnvBound q0 (aa + bb * Y u) (regProfileRhs ε W f0 u (momentOf w u) γ) := by
          intro u hu γ hγ
          exact envBound_regProfileRhs_affine hε hq0 hσ hCW hgam W hW D.hf0mono D.hf0env
            D.sf0_nonneg hB00 hBmono hBnn hBone (monoHull_monotone S) (monoHull_nonneg S)
            hu n (hlow u hu) (hap u hu) (hb0 u hu) γ hγ
        -- the Duhamel integral, bounded against the affine envelope at each frozen `(k, η)`
        have hnormint : ∀ p r : ℝ, p ≤ r → Set.Icc p r ⊆ Set.Icc (-σ) σ →
            ∀ γ : Fin d → ℕ, ∑ j, γ j = n + 1 →
            ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            mixedBracket k η ^ q0 * ‖∫ s in p..r, regProfileRhs ε W f0 s (momentOf w s) γ k η‖
              ≤ ∫ u in p..r, (aa + bb * Y u) := by
          intro p r hpr hsub γ hγ k η
          have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
            Real.rpow_nonneg (mixedBracket_nonneg _ _) _
          have hwc : ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)‖ = mixedBracket k η ^ q0 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
          have hsubI : Set.uIcc p r ⊆ Set.Icc (-σ) σ := by
            rw [Set.uIcc_of_le hpr]
            exact hsub
          have hgint : IntervalIntegrable (fun u => aa + bb * Y u) volume p r :=
            ((continuousOn_const.add (continuousOn_const.mul hYcont)).mono
              hsubI).intervalIntegrable
          have hae : ∀ᵐ u : ℝ, u ∈ Set.Ioc p r →
              ‖((mixedBracket k η ^ q0 : ℝ) : ℂ) * regProfileRhs ε W f0 u (momentOf w u) γ k η‖
                ≤ aa + bb * Y u := by
            refine Filter.Eventually.of_forall fun u hu => ?_
            have huI : u ∈ Set.Icc (-σ) σ := hsub (Set.Ioc_subset_Icc_self hu)
            rw [norm_mul, hwc]
            exact hrhs u huI γ hγ k η
          have hpull : ((mixedBracket k η ^ q0 : ℝ) : ℂ)
                * ∫ s in p..r, regProfileRhs ε W f0 s (momentOf w s) γ k η
              = ∫ s in p..r, ((mixedBracket k η ^ q0 : ℝ) : ℂ)
                  * regProfileRhs ε W f0 s (momentOf w s) γ k η :=
            (intervalIntegral.integral_const_mul _ _).symm
          calc mixedBracket k η ^ q0
                * ‖∫ s in p..r, regProfileRhs ε W f0 s (momentOf w s) γ k η‖
              = ‖((mixedBracket k η ^ q0 : ℝ) : ℂ)
                  * ∫ s in p..r, regProfileRhs ε W f0 s (momentOf w s) γ k η‖ := by
                rw [norm_mul, hwc]
            _ = ‖∫ s in p..r, ((mixedBracket k η ^ q0 : ℝ) : ℂ)
                  * regProfileRhs ε W f0 s (momentOf w s) γ k η‖ := by rw [hpull]
            _ ≤ ∫ u in p..r, (aa + bb * Y u) :=
                intervalIntegral.norm_integral_le_of_norm_le hpr hae hgint
        -- the forward integral inequality, supremised over the order
        have hfwdint : ∀ x : ℝ, 0 ≤ x → x ≤ σ →
            Y x ≤ Sin (n + 1) + ∫ u in (0 : ℝ)..x, (aa + bb * Y u) := by
          intro x hx0 hxσ
          have hsub : Set.Icc (0 : ℝ) x ⊆ Set.Icc (-σ) σ := by
            intro s hs
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hxI : x ∈ Set.Icc (-σ) σ := ⟨by linarith, hxσ⟩
          have hnn : (0 : ℝ) ≤ ∫ u in (0 : ℝ)..x, (aa + bb * Y u) := by
            refine intervalIntegral.integral_nonneg hx0 fun u hu => ?_
            have huI : u ∈ Set.Icc (-σ) σ := hsub hu
            nlinarith [hYnn u huI, hbb0, haa0]
          refine envSupOrder_le (by linarith [D.sin_nonneg (n + 1)]) ?_
          intro γ hγ k η
          have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
            Real.rpow_nonneg (mixedBracket_nonneg _ _) _
          have hn : ‖momentOf w x γ k η‖
              ≤ ‖f_in γ k η‖
                + ‖∫ s in (0 : ℝ)..x, regProfileRhs ε W f0 s (momentOf w s) γ k η‖ := by
            rw [hduh x hxI γ k η]
            exact norm_add_le _ _
          have hmul := mul_le_mul_of_nonneg_left hn hw0
          rw [mul_add] at hmul
          have hdat : mixedBracket k η ^ q0 * ‖f_in γ k η‖ ≤ Sin (n + 1) := by
            have h := D.hinenv γ k η
            rwa [hγ] at h
          have hintb := hnormint 0 x hx0 hsub γ hγ k η
          linarith
        -- the backward integral inequality, by the reflection `s ↦ −s`
        have hbwdint : ∀ x : ℝ, 0 ≤ x → x ≤ σ →
            Y (-x) ≤ Sin (n + 1) + ∫ u in (0 : ℝ)..x, (aa + bb * Y (-u)) := by
          intro x hx0 hxσ
          have hsub : Set.Icc (-x) (0 : ℝ) ⊆ Set.Icc (-σ) σ := by
            intro s hs
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hxI : -x ∈ Set.Icc (-σ) σ := ⟨by linarith, by linarith⟩
          have hrefl : (∫ u in (0 : ℝ)..x, (aa + bb * Y (-u)))
              = ∫ u in (-x)..(0 : ℝ), (aa + bb * Y u) := by
            have hcn := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x)
              (f := fun u : ℝ => aa + bb * Y u)
            rw [hcn, neg_zero]
          rw [hrefl]
          have hnn : (0 : ℝ) ≤ ∫ u in (-x)..(0 : ℝ), (aa + bb * Y u) := by
            refine intervalIntegral.integral_nonneg (by linarith) fun u hu => ?_
            have huI : u ∈ Set.Icc (-σ) σ := hsub hu
            nlinarith [hYnn u huI, hbb0, haa0]
          refine envSupOrder_le (by linarith [D.sin_nonneg (n + 1)]) ?_
          intro γ hγ k η
          have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
            Real.rpow_nonneg (mixedBracket_nonneg _ _) _
          have hn : ‖momentOf w (-x) γ k η‖
              ≤ ‖f_in γ k η‖
                + ‖∫ s in (0 : ℝ)..(-x), regProfileRhs ε W f0 s (momentOf w s) γ k η‖ := by
            rw [hduh (-x) hxI γ k η]
            exact norm_add_le _ _
          have hmul := mul_le_mul_of_nonneg_left hn hw0
          rw [mul_add] at hmul
          have hflip : ‖∫ s in (0 : ℝ)..(-x), regProfileRhs ε W f0 s (momentOf w s) γ k η‖
              = ‖∫ s in (-x)..(0 : ℝ), regProfileRhs ε W f0 s (momentOf w s) γ k η‖ := by
            rw [intervalIntegral.integral_symm, norm_neg]
          have hdat : mixedBracket k η ^ q0 * ‖f_in γ k η‖ ≤ Sin (n + 1) := by
            have h := D.hinenv γ k η
            rwa [hγ] at h
          have hintb := hnormint (-x) 0 (by linarith) hsub γ hγ k η
          rw [hflip] at hmul
          linarith
        -- the scalar Grönwall, once on each side of the base time
        have hkey : ∀ t ∈ Set.Icc (-σ) σ,
            Y t ≤ (Sin (n + 1) + aa * σ) * Real.exp (bb * σ) := by
          intro t ht
          set ρ : ℝ := |t| with hρdef
          have hρ0 : 0 ≤ ρ := abs_nonneg t
          have hρσ : ρ ≤ σ := abs_le.mpr ⟨ht.1, ht.2⟩
          have hmemρ : ρ ∈ Set.Icc (0 : ℝ) ρ := Set.right_mem_Icc.mpr hρ0
          have hIccsub : Set.Icc (0 : ℝ) ρ ⊆ Set.Icc (-σ) σ := by
            intro s hs
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hIccsubn : ∀ s ∈ Set.Icc (0 : ℝ) ρ, -s ∈ Set.Icc (-σ) σ := by
            intro s hs
            exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
          have hmaj : (Sin (n + 1) + aa * ρ) * Real.exp (bb * ρ)
              ≤ (Sin (n + 1) + aa * σ) * Real.exp (bb * σ) := by
            have hexp : Real.exp (bb * ρ) ≤ Real.exp (bb * σ) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hρσ hbb0)
            have hlin : Sin (n + 1) + aa * ρ ≤ Sin (n + 1) + aa * σ := by
              nlinarith [hρσ, haa0]
            exact mul_le_mul hlin hexp (Real.exp_pos _).le
              (add_nonneg (D.sin_nonneg (n + 1)) (mul_nonneg haa0 hσ))
          rcases le_or_gt 0 t with hts | hts
          · have habs : ρ = t := abs_of_nonneg hts
            have hgron := le_mul_exp_of_integral_le (Y := Y) (Y0 := Sin (n + 1)) haa0 hbb0
              (D.sin_nonneg (n + 1)) hρ0 (hYcont.mono hIccsub)
              (fun u hu => hYnn u (hIccsub hu))
              (fun u hu => hfwdint u hu.1 (le_trans hu.2 hρσ)) ρ hmemρ
            have hat : Y t ≤ (Sin (n + 1) + aa * ρ) * Real.exp (bb * ρ) := by
              rw [← habs]
              exact hgron
            linarith
          · have habs : ρ = -t := abs_of_neg hts
            have hcontn : ContinuousOn (fun s => Y (-s)) (Set.Icc (0 : ℝ) ρ) :=
              hYcont.comp (Continuous.continuousOn continuous_neg) fun s hs => hIccsubn s hs
            have hgron := le_mul_exp_of_integral_le (Y := fun s => Y (-s)) (Y0 := Sin (n + 1))
              haa0 hbb0 (D.sin_nonneg (n + 1)) hρ0 hcontn
              (fun u hu => hYnn (-u) (hIccsubn u hu))
              (fun u hu => hbwdint u hu.1 (le_trans hu.2 hρσ)) ρ hmemρ
            have hgron2 : Y (-ρ) ≤ (Sin (n + 1) + aa * ρ) * Real.exp (bb * ρ) := hgron
            have htneg : t = -ρ := by rw [habs, neg_neg]
            have hat : Y t ≤ (Sin (n + 1) + aa * ρ) * Real.exp (bb * ρ) := by
              rw [htneg]
              exact hgron2
            linarith
        -- and the closed form is the second `max` arm of the recursion, on the nose
        have harm : (Sin (n + 1) + aa * σ) * Real.exp (bb * σ) ≤ Bhi (n + 1) := by
          rw [hBhidef, barrierHiConst_succ]
          exact le_max_right _ _
        intro β hβ t ht
        rcases Nat.lt_or_ge (∑ j, β j) (n + 1) with hlt | hge
        · exact ih β (by omega) t ht
        · have hβn : ∑ j, β j = n + 1 := le_antisymm hβ hge
          rw [hβn]
          exact (hYenv t ht β hβn).mono (le_trans (hkey t ht) harm)
  intro t ht β
  exact hmain (∑ j, β j) β le_rfl t ht

end

end Limit

end LandauDamping
