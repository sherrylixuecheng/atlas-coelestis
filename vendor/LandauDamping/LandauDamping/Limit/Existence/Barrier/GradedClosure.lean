import LandauDamping.Limit.Existence.Barrier.GradedBudget
import LandauDamping.Limit.Existence.Barrier.Main
import LandauDamping.Limit.Existence.HiParam

/-!
# P20 graded barrier — the closure estimate, at flat hypotheses

`_formalization/p20_apriori_barrier.blueprint.md` §10, items 16, 17 and 18. Three statements, and
between them they are the whole *estimate* content of the graded barrier: the per-order envelope of
the Duhamel right-hand side stated without a `Limit.PicardSetupHi` (item 16), the order-`0` slice
(item 17), and the closure at order `n + 1` that is **affine in the order-`(n+1)` unknown** with
every other slot a constant (item 18). `Limit/Existence/Barrier/GradedGrowth.lean`'s per-order
Grönwall consumes exactly the last of these.

## 1. Why the hypotheses are flat (item 16)

`Limit.RegIterHi.envBound_regProfileRhs_momentOf` (`Existence/HiParam.lean`) already proves item
16's inequality — but at a `Limit.PicardSetupHi`, whose `r`, `T` and budget the barrier does not
have and cannot build: the barrier quantifies over an arbitrary `w` carrying only the four
`hbarrierHi`
conjuncts. `Limit.envBound_regProfileRhs_of_graded` is that proof with the setup's fields spelled
out as ordinary hypotheses. **No new estimate content** — it is
`Limit.envBound_regProfileRhs` followed by `Limit.rhsMomentEnvConst_le_of_order`, exactly as the
setup version is. This mirrors order `0`, where `Limit.regIterZero_of_duhamel` plays the same role.

## 2. The affine closure, and the three things that had to hold at once (item 18)

The graded Grönwall at order `n + 1` needs the right-hand side bounded by

    step(n+1)·B̂(n)  +  Top·envSupOrder q₀ (n+1) (momentOf w u) ,

i.e. **affine in the order-`(n+1)` unknown `Y = envSupOrder q₀ (n+1) (momentOf w u)`, with the
coefficient `Top` and every other slot already known**. `Limit.envBound_regProfileRhs_of_graded`
asks for a *globally* quantified budget `Sh : ℕ → ℝ` dominating `momentOf w u` at **every** order,
so the proof must hand it a mixed family:

    gradedMix B̂ S_ap n Y m  =  B̂ m               (m ≤ n)      -- already-barriered orders
                             =  B̂ n + Y           (m = n + 1)  -- the unknown, its only occurrence
                             =  B̂ n + Y + S_ap m  (m > n + 1)  -- the a-priori constant, inert

Three facts had to hold **simultaneously**, none of them checked by a green build in isolation
(blueprint risk R-H1); all three were verified against the landed declarations before this file's
proofs were written, and all three hold.

* **`Limit.gradedMix` is monotone**, which `Limit.rhsMomentEnvConst_le_of_order`'s `hmono` demands
  of the whole family. The three seams are `B̂ n ≤ B̂ n + Y` (needs `0 ≤ Y`, and
  `Limit.envSupOrder_nonneg` supplies it with no hypothesis at all),
  `B̂ n + Y ≤ B̂ n + Y + S_ap (n+2)` (needs `0 ≤ S_ap`), and `Monotone S_ap` above `n + 1`.
* **The a-priori constant `S_ap` appears nowhere at index `n + 1`.** This is the load-bearing
  *design* fact: the collapse's top slot `Sh(∑β)` lands in the **conclusion**, so putting
  `S_ap (n+1)` there would carry the arbitrary, solution-dependent a-priori constant into the
  barrier and make the estimate a tautology. `Limit.gradedMix_top` is `B̂ n + Y` on the nose, and
  the conclusion below mentions `S_ap` nowhere.
* **`Limit.rhsMomentEnvConst` really reads its budget only at indices `≤ β`,** which is what makes
  the values above `n + 1` inert in the constant. Read off the definitions rather than off the type:
  `Limit.rhsMomentEnvConst` reads `S` only through `Limit.regQuadMomentEnv d hε q₀ T C_W S₀ S R α`,
  which is `Limit.sepsMomentEnv d α (fun β => … dtSepsMomentEnv d T ε β S (R β))`; and
  `Limit.sepsMomentEnv d α f = ∑ γ ∈ Finset.Iic α, … * f (α − γ)` evaluates its argument only at
  multi-indices `α − γ` with `γ ≤ α`, hence **componentwise `≤ α`**, hence at total orders
  `≤ ∑ j, α j`. The inner `Limit.dtSepsMomentEnv d T ε β S R` is
  `dtTopConst·sepsMomentEnv d β S + |β|·R`, which descends once more. So at `∑ β = n + 1` the values
  of `S_ap` above `n + 1` are never read; they exist **only** to satisfy
  `Limit.envBound_regProfileRhs`'s globally quantified `hb`.

The last point is why `hap`, the a-priori envelope, may be an arbitrary sequence with no relation to
the barrier: it is spent entirely above the top order.

## 3. Where the `L²` layer is spent (item 17)

`Limit.barrierHi_zeroth` is the **only** place the order-`0` packet's two-norm machinery — the
exact skew-cancellation, the `L²` energy identity and its Grönwall — enters the graded chain, and it
enters once, through `Limit.barrier_regProfileRhsZero`. Above order `0` the equation is *linear* in
the unknown (the field factor reads the family only through `b 0`, which the barrier has already
bounded), so there is nothing to cancel and no identity to form. The proof is the four-conjunct
translation at `β = 0` — `Limit.regProfileRhs_zero_eq` plus `Limit.momentOf_zero` — and nothing
else.

## Interval and regime

Every `d`, every `0 < ε`. Items 16 and 18 hold at every `0 ≤ q₀`, `C_W > 0`, `γ ≥ 1`, at every
horizon `0 ≤ T` (resp. `0 ≤ σ`) and at every time of the **closed two-sided** window `[−σ, σ]`; the
horizon slot is **absolute**, reached from window membership by `abs_le`. Item 17 additionally needs
`q₀ > d` (`MATH-P20-barrier-q0-threshold`) and the three conjugate symmetries of
`MATH-P08-Wreal`, both inherited from `Limit.barrier_regProfileRhsZero` and neither removable here.
No smallness condition appears anywhere in this file, at any order or horizon.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`. Item 17 is `prop:P00-continuation`'s
`β = 0` instance; items 16 and 18 are bridges of the formalization and carry no separate label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 16 — the graded Duhamel envelope at flat hypotheses -/

/-- **Blueprint item 16 — `eq:reg-profile`'s right-hand side at order `β`, collapsed to the total
order, at flat hypotheses:**

    ⟨k,η⟩^{q₀}‖R_ε[f⁰](t, b)_β (k,η)‖  ≤  Top(T)·Ŝ(|β|) + Low(T,|β|)·Ŝ(|β| − 1) .

This is `Limit.RegIterHi.envBound_regProfileRhs_momentOf` (`Existence/HiParam.lean`) with the
`Limit.PicardSetupHi`'s fields spelled out as ordinary hypotheses, because the barrier quantifies
over an arbitrary `w` and cannot build a setup: it has no `r`, no base time and no budget. **No new
estimate content** — `Limit.envBound_regProfileRhs` followed by the collapse
`Limit.rhsMomentEnvConst_le_of_order`, in that order and nothing else.

Note the two budget slots: the family's own graded budget `Sh`, and the **zeroth** moment's
envelope `S₀` in its own separate slot. They are separate because `Limit.regProfileRhs`'s field
factor reads the family only through `b 0`, which is what makes the constant linear rather than
quadratic in the graded unknown — and is the whole reason the graded layer needs no cancellation.

Interval and regime: every `0 ≤ q₀`, `C_W > 0`, `γ ≥ 1`, every **absolute** horizon `0 ≤ T` and
every `|t| ≤ T`; the budget `Sh` must be monotone, nonnegative and `≥ 1` at order `0` — the last is
where `Limit.rhsMomentEnvConst_le_of_order`'s `hone` is spent and is what
`Limit.monoHull` exists to supply.

Faithfulness: exact (a bridge; no source label). -/
theorem envBound_regProfileRhs_of_graded {ε q0 T C_W gamma S0 t : ℝ} {Sf0 Sh : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hT : 0 ≤ T) (htT : |t| ≤ T) (hCW : 0 < C_W)
    (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0mono : Monotone Sf0)
    (hf0env : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hSf0 : ∀ n, 0 ≤ Sf0 n) (hS0 : 0 ≤ S0)
    (hmono : Monotone Sh) (hnn : ∀ n, 0 ≤ Sh n) (hone : 1 ≤ Sh 0)
    {b : (Fin d → ℕ) → MixedCoeffField d d}
    (hb : ∀ β : Fin d → ℕ, EnvBound q0 (Sh (∑ j, β j)) (b β))
    (hb0 : EnvBound q0 S0 (b 0)) (β : Fin d → ℕ) :
    EnvBound q0
      (rhsMomentTop d hε q0 T C_W S0 * Sh (∑ j, β j)
        + rhsMomentLow d hε q0 T C_W S0 Sf0 (∑ j, β j) * Sh ((∑ j, β j) - 1))
      (regProfileRhs ε W f0 t b β) := by
  have hR0 : ∀ γ : Fin d → ℕ,
      0 ≤ Nonlinear.GammaConst d (∑ j, γ j) * Sh ((∑ j, γ j) - 1) := fun γ =>
    mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (hnn _)
  have hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 →
      sepsMomentEnv d (γ - Pi.single i 1) (fun δ => Sh (∑ j, δ j))
        ≤ Nonlinear.GammaConst d (∑ j, γ j) * Sh ((∑ j, γ j) - 1) := fun γ i hi =>
    sepsMomentEnv_sub_single_le d hmono hnn γ i hi
  have henv : EnvBound q0
      (rhsMomentEnvConst d hε q0 T C_W S0 Sf0 (fun γ => Sh (∑ j, γ j))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * Sh ((∑ j, γ j) - 1)) β)
      (regProfileRhs ε W f0 t b β) :=
    envBound_regProfileRhs hε hq0 htT hCW hgam W hW hf0mono hf0env hb hb0 hR0 hR β
  exact henv.mono (rhsMomentEnvConst_le_of_order d hε (q0 := q0) (Sf0 := Sf0) (Sh := Sh)
    hT hCW.le hS0 hSf0 hmono hnn hone β)

/-! ## Item 17 — the order-`0` slice, where the whole `L²` layer is spent -/

/-- **Blueprint item 17 — the order-`0` barrier, applied to a graded solution's zeroth moment.**

Every graded solution `w` of the Duhamel identity from `0` with datum `f_in` that has smooth
velocity fibres, an interval-integrable graded right-hand side and an a-priori graded envelope on
`[−σ, σ]` obeys the **order-`0`** barrier there:

    ∀ t ∈ [−σ, σ],
      EnvBound q₀ (Limit.barrierConst d hε q₀ σ C_W γ (S_{f⁰} 0) (S_in 0) N_in) (w t) .

**This is the single place the order-`0` packet's two-norm layer enters the graded chain** — the
exact skew-cancellation of `lem:P00-L2`, the `L²` energy identity, its Grönwall — and it enters
exactly once, through `Limit.barrier_regProfileRhsZero`. Nothing above order `0` re-forms an energy
identity, because there the equation is linear in the unknown.

The proof is the four-conjunct translation at `β = 0` and nothing else:
`Limit.regProfileRhs_zero_eq`
identifies the graded vector field at `β = 0` with the order-`0` one, `Limit.momentOf_zero`
identifies `momentOf w t 0` with `w t`, `Limit.continuous_of_contDiff_chart` weakens the smooth
fibres to continuous ones, and the graded `∃ S : ℕ → ℝ` conjunct gives order `0`'s `∃ S : ℝ` at
`S 0`.

Interval and regime: `0 ≤ σ`, the **closed two-sided** window `[−σ, σ]`; `q₀ > d`, `C_W > 0`,
`γ ≥ 1`, and the datum's `L²` size `N_in`.

Faithfulness: **weaker: it inherits every divergence of `Limit.barrier_regProfileRhsZero` —
`q₀ > d` (`MATH-P20-barrier-q0-threshold`), conjugate symmetry of `Ŵ`, of the equilibrium and of
the datum (`MATH-P08-Wreal`), and the datum's `L²` size `N_in`, none of which `ass:P00-potential`
or `Limit.MomentData` as landed supplies; and the bound is two-sided in time where the source states
`[0, T]`.** -/
theorem barrierHi_zeroth {ε q0 C_W gamma Nin σ : ℝ} {Sf0 Sin : ℕ → ℝ} (hε : 0 < ε)
    (hd : (d : ℝ) < q0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (D : MomentData d q0 Sf0 Sin f0 f_in)
    (hf0conj : conjRefl (f0 0) = f0 0) (hinconj : conjRefl (f_in 0) = f_in 0)
    (hNin : mixedL2Norm (f_in 0) ≤ Nin)
    {w : ℝ → MixedCoeffField d d} (hσ : 0 ≤ σ)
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
    ∀ t ∈ Set.Icc (-σ) σ,
      EnvBound q0 (barrierConst d hε q0 σ C_W gamma (Sf0 0) (Sin 0) Nin) (w t) := by
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := MomentData.sum_zero_multiIndex d
  -- the graded vector field at `β = 0` **is** the order-`0` one, on the nose
  have hfun : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (fun s => regProfileRhs ε W f0 s (momentOf w s) 0 k η)
        = fun s => regProfileRhsZero ε W f0 s (w s) k η := by
    intro k η
    funext s
    rw [regProfileRhs_zero_eq, momentOf_zero]
  have hcont0 : ∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k) :=
    fun t ht k => continuous_of_contDiff_chart (hsm t ht k)
  have hint0 : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t := by
    intro t ht k η
    have h := hint t ht 0 k η
    rwa [hfun k η] at h
  have henv0 : ∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t) := by
    obtain ⟨S, hS⟩ := henv
    refine ⟨S 0, fun t ht => ?_⟩
    have h := hS t ht 0
    rwa [hsum0, momentOf_zero] at h
  have hduh0 : ∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      w t k η = f_in 0 k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η := by
    intro t ht k η
    have h := hduh t ht 0 k η
    rwa [momentOf_zero, hfun k η] at h
  exact barrier_regProfileRhsZero hε hd (D.sf0_nonneg 0) hCW hgam W hW hWconj
    D.hf0envZero D.hf0cont hf0conj D.hinenvZero hinconj hNin σ w hσ hcont0 hint0 henv0 hduh0

/-! ## Item 18 — the mixed family, and the affine closure at order `n + 1`

The three checks of blueprint risk **R-H1** are discharged by `Limit.gradedMix_monotone` (monotone
across both seams), by `Limit.gradedMix_top` (the a-priori constant is absent at `n + 1`) and by the
reading of `Limit.sepsMomentEnv`'s `Finset.Iic` recorded in the module docstring (the values above
`n + 1` are inert in the constant). -/

/-- **The mixed budget family of the graded closure.**

    gradedMix B̂ S_ap n Y m  =  B̂ m               (m ≤ n)
                             =  B̂ n + Y           (m = n + 1)
                             =  B̂ n + Y + S_ap m  (m > n + 1)

Below the top order it is the barrier already proved; **at** the top order it is the barrier one
order down plus the unknown `Y`, and **nowhere at that index does the arbitrary a-priori constant
`S_ap` appear** — that placement is the whole design, because the top slot lands in the conclusion
of `Limit.rhsMomentEnvConst_le_of_order` and an `S_ap (n+1)` there would carry a
solution-dependent constant into the barrier. Above the top order the a-priori constant is used
freely, because `Limit.rhsMomentEnvConst` never reads its budget above the order it is evaluated
at; those values exist only to satisfy `Limit.envBound_regProfileRhs`'s globally quantified budget
hypothesis.

Faithfulness: exact (a definition; no source label). -/
def gradedMix (Bhi Sap : ℕ → ℝ) (n : ℕ) (Y : ℝ) : ℕ → ℝ :=
  fun m => if m ≤ n then Bhi m
           else if m = n + 1 then Bhi n + Y
           else Bhi n + Y + Sap m

/-- Below the top order the mixed family is the barrier. Faithfulness: exact (helper). -/
theorem gradedMix_of_le (Bhi Sap : ℕ → ℝ) (n : ℕ) (Y : ℝ) {m : ℕ} (hm : m ≤ n) :
    gradedMix Bhi Sap n Y m = Bhi m := by
  simp only [gradedMix, if_pos hm]

/-- At the previous order the mixed family is the barrier — the `Ŝ(|β| − 1)` slot of the collapse.

Faithfulness: exact (helper). -/
theorem gradedMix_low (Bhi Sap : ℕ → ℝ) (n : ℕ) (Y : ℝ) :
    gradedMix Bhi Sap n Y n = Bhi n :=
  gradedMix_of_le Bhi Sap n Y le_rfl

/-- **At the top order the mixed family is `B̂ n + Y`, and the a-priori constant is absent.** This
is R-H1's second check, and it is a `rfl`-level fact about the definition rather than an estimate:
the arbitrary constant simply is not written at this index.

Faithfulness: exact (helper). -/
theorem gradedMix_top (Bhi Sap : ℕ → ℝ) (n : ℕ) (Y : ℝ) :
    gradedMix Bhi Sap n Y (n + 1) = Bhi n + Y := by
  have h1 : ¬ (n + 1 ≤ n) := by omega
  simp only [gradedMix, if_neg h1, if_true]

/-- Above the top order the mixed family carries the a-priori constant. These values are **inert**
in `Limit.rhsMomentEnvConst` at order `n + 1` (module docstring, R-H1's third check) and exist only
to satisfy `Limit.envBound_regProfileRhs`'s globally quantified budget hypothesis.

Faithfulness: exact (helper). -/
theorem gradedMix_of_gt (Bhi Sap : ℕ → ℝ) (n : ℕ) (Y : ℝ) {m : ℕ} (hm : n + 1 < m) :
    gradedMix Bhi Sap n Y m = Bhi n + Y + Sap m := by
  have h1 : ¬ (m ≤ n) := by omega
  have h2 : ¬ (m = n + 1) := by omega
  simp only [gradedMix, if_neg h1, if_neg h2]

/-- **The mixed family is monotone** — R-H1's first check, and the hypothesis
`Limit.rhsMomentEnvConst_le_of_order` asks of the whole budget.

Three seams, and each needs exactly one hypothesis: `Monotone B̂` below `n`, `0 ≤ Y` at the step
from `n` to `n + 1`, `0 ≤ S_ap (n+2)` at the step from `n + 1` to `n + 2`, and `Monotone S_ap`
above. Note that `0 ≤ Y` is free wherever this is applied, because `Y` is a
`Limit.envSupOrder` and `Limit.envSupOrder_nonneg` needs no hypothesis at all.

Faithfulness: exact (helper). -/
theorem gradedMix_monotone {Bhi Sap : ℕ → ℝ} {n : ℕ} {Y : ℝ} (hB : Monotone Bhi)
    (hSapmono : Monotone Sap) (hY : 0 ≤ Y) (hSapnn : ∀ m, 0 ≤ Sap m) :
    Monotone (gradedMix Bhi Sap n Y) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases lt_trichotomy m n with hm | hm | hm
  · rw [gradedMix_of_le _ _ _ _ hm.le, gradedMix_of_le _ _ _ _ (by omega : m + 1 ≤ n)]
    exact hB (Nat.le_succ m)
  · subst hm
    rw [gradedMix_low, gradedMix_top]
    linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | h1
    · rw [← h1, gradedMix_top, gradedMix_of_gt _ _ _ _ (by omega : n + 1 < n + 1 + 1)]
      linarith [hSapnn (n + 1 + 1)]
    · rw [gradedMix_of_gt _ _ _ _ h1, gradedMix_of_gt _ _ _ _ (by omega : n + 1 < m + 1)]
      linarith [hSapmono (Nat.le_succ m)]

/-- The mixed family is nonnegative at every order.

Faithfulness: exact (helper). -/
theorem gradedMix_nonneg {Bhi Sap : ℕ → ℝ} {n : ℕ} {Y : ℝ} (hBnn : ∀ m, 0 ≤ Bhi m) (hY : 0 ≤ Y)
    (hSapnn : ∀ m, 0 ≤ Sap m) (m : ℕ) : 0 ≤ gradedMix Bhi Sap n Y m := by
  rcases lt_trichotomy m (n + 1) with h | h | h
  · rw [gradedMix_of_le _ _ _ _ (by omega : m ≤ n)]
    exact hBnn m
  · rw [h, gradedMix_top]
    linarith [hBnn n]
  · rw [gradedMix_of_gt _ _ _ _ h]
    linarith [hBnn n, hSapnn m]

/-- The mixed family is at least `1` at order `0`, at **every** `n` — the order-`0` slot is always
in the low branch. This is what feeds `Limit.rhsMomentEnvConst_le_of_order`'s `hone`.

Faithfulness: exact (helper). -/
theorem gradedMix_zero_le {Bhi Sap : ℕ → ℝ} {n : ℕ} {Y : ℝ} (hBone : 1 ≤ Bhi 0) :
    1 ≤ gradedMix Bhi Sap n Y 0 := by
  rw [gradedMix_of_le _ _ _ _ (Nat.zero_le n)]
  exact hBone

/-- **Blueprint item 18 — the graded closure at order `n + 1`, affine in the order-`(n+1)`
unknown.** For a family whose orders `≤ n` are already inside the barrier `B̂`, whose zeroth moment
is inside `B₀`, and which carries *some* a-priori graded envelope `S_ap` at every order,

    ⟨k,η⟩^{q₀}‖R_ε[f⁰](u, momentOf w u)_β (k,η)‖
        ≤  step(n+1)·B̂(n)  +  Top·envSupOrder q₀ (n+1) (momentOf w u)      (∑ β = n + 1)

with `step = Limit.barrierHiStep` and `Top = Limit.rhsMomentTop`. **Every coefficient is a constant
of the parameters and of the already-proved lower orders; the only occurrence of the unknown is the
single linear term `Top·Y`.** That is exactly the shape
`Limit.le_mul_exp_of_integral_le` consumes, which is why the per-order Grönwall of
`Limit/Existence/Barrier/GradedGrowth.lean` needs no new scalar lemma.

**The a-priori constant `S_ap` does not appear in the conclusion**, at any index. It is spent
entirely on orders `> n + 1`, where `Limit.rhsMomentEnvConst` never reads it (module docstring,
R-H1); its only job is to make
`Limit.envBound_regProfileRhs_of_graded`'s *globally* quantified budget hypothesis satisfiable. If
it did appear at index `n + 1` the barrier would inherit an arbitrary solution-dependent constant
and the estimate would be a tautology.

Interval and regime: `0 ≤ σ`, `u ∈ [−σ, σ]`, every `0 ≤ q₀`, `C_W > 0`, `γ ≥ 1`; the horizon slot
is the **absolute** `σ`, reached from `hu` by `abs_le`. No smallness condition at any order.

Faithfulness: exact (a bridge; no source label). -/
theorem envBound_regProfileRhs_affine {ε q0 σ C_W gamma B0 : ℝ} {Sf0 Bhi Sap : ℕ → ℝ}
    (hε : 0 < ε) (hq0 : 0 ≤ q0) (hσ : 0 ≤ σ) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0mono : Monotone Sf0)
    (hf0env : ∀ α : Fin d → ℕ, EnvBound (q0 + 1) (Sf0 (∑ j, α j)) (f0 α))
    (hSf0 : ∀ n, 0 ≤ Sf0 n) (hB0 : 0 ≤ B0)
    (hBmono : Monotone Bhi) (hBnn : ∀ m, 0 ≤ Bhi m) (hBone : 1 ≤ Bhi 0)
    (hSapmono : Monotone Sap) (hSapnn : ∀ m, 0 ≤ Sap m)
    {w : ℝ → MixedCoeffField d d} {u : ℝ} (hu : u ∈ Set.Icc (-σ) σ) (n : ℕ)
    (hlow : ∀ γ : Fin d → ℕ, ∑ j, γ j ≤ n →
      EnvBound q0 (Bhi (∑ j, γ j)) (momentOf w u γ))
    (hap : ∀ γ : Fin d → ℕ, EnvBound q0 (Sap (∑ j, γ j)) (momentOf w u γ))
    (hb0 : EnvBound q0 B0 (momentOf w u 0))
    (β : Fin d → ℕ) (hβ : ∑ j, β j = n + 1) :
    EnvBound q0
      (barrierHiStep d hε q0 σ C_W B0 Sf0 (n + 1) * Bhi n
        + rhsMomentTop d hε q0 σ C_W B0 * envSupOrder q0 (n + 1) (momentOf w u))
      (regProfileRhs ε W f0 u (momentOf w u) β) := by
  have habs : |u| ≤ σ := abs_le.mpr ⟨hu.1, hu.2⟩
  -- the a-priori envelope, read at the single order `n + 1`
  have hapOrder : ∀ γ : Fin d → ℕ, ∑ j, γ j = n + 1 →
      EnvBound q0 (Sap (n + 1)) (momentOf w u γ) := by
    intro γ hγ
    have h := hap γ
    rwa [hγ] at h
  have hYnn : (0 : ℝ) ≤ envSupOrder q0 (n + 1) (momentOf w u) := envSupOrder_nonneg hapOrder
  -- the mixed family, and the three budget hypotheses item 16 asks of it
  have hShmono : Monotone (gradedMix Bhi Sap n (envSupOrder q0 (n + 1) (momentOf w u))) :=
    gradedMix_monotone hBmono hSapmono hYnn hSapnn
  have hShnn : ∀ m, 0 ≤ gradedMix Bhi Sap n (envSupOrder q0 (n + 1) (momentOf w u)) m :=
    gradedMix_nonneg hBnn hYnn hSapnn
  have hShone : (1 : ℝ) ≤ gradedMix Bhi Sap n (envSupOrder q0 (n + 1) (momentOf w u)) 0 :=
    gradedMix_zero_le hBone
  -- the globally quantified budget hypothesis, in its three branches
  have hb : ∀ γ : Fin d → ℕ,
      EnvBound q0 (gradedMix Bhi Sap n (envSupOrder q0 (n + 1) (momentOf w u)) (∑ j, γ j))
        (momentOf w u γ) := by
    intro γ
    rcases lt_trichotomy (∑ j, γ j) (n + 1) with hlt | heq | hgt
    · have hle : ∑ j, γ j ≤ n := by omega
      rw [gradedMix_of_le _ _ _ _ hle]
      exact hlow γ hle
    · rw [heq, gradedMix_top]
      refine (envBound_envSupOrder hapOrder γ heq).mono ?_
      linarith [hBnn n]
    · rw [gradedMix_of_gt _ _ _ _ hgt]
      refine (hap γ).mono ?_
      linarith [hBnn n]
  have hmain := envBound_regProfileRhs_of_graded (T := σ) (t := u)
    (Sh := gradedMix Bhi Sap n (envSupOrder q0 (n + 1) (momentOf w u)))
    hε hq0 hσ habs hCW hgam W hW hf0mono hf0env hSf0 hB0 hShmono hShnn hShone hb hb0 β
  refine hmain.mono ?_
  rw [hβ, gradedMix_top, Nat.add_sub_cancel, gradedMix_low, barrierHiStep]
  exact le_of_eq (by ring)

end

end Limit

end LandauDamping
