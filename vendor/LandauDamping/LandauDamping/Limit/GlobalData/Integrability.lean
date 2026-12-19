import LandauDamping.Limit.GlobalData.Envelope
import LandauDamping.Limit.GlobalData.ModulusSameExponentClass
import LandauDamping.Limit.GlobalData.Trace
import LandauDamping.Limit.Forcing.Assembly

/-!
# P22 Layer D item D3 — `GlobalData09`'s six `IntegrableOn` clauses at the constructed solution

`LandauDamping.GlobalData09` carries six integrability side conditions, all on the half-open
window `Set.Ioc 0 T` of an arbitrary horizon `0 ≤ T`:

    intI1 : ⟨τ⟩𝖱                intI2 : ⟨τ⟩²𝖱              intD  : (−λ̇)𝖣
    intER : ⟨τ⟩𝖱𝖤               intQR : ⟨τ⟩²𝖱𝖰             intG  : 𝖦 .

This module discharges all six at the solution P22 Layer A constructs, at
`R := Limit.traceRreg P ε S.a` (Layer B5) and `G := Limit.forcingG P W b Bg S.a` (Layer B1).

## What this item actually needs — and what it does **not**

The blueprint's sketch for D3 routes every one of the six through Layer E6
(`Limit.continuous_solution_in_time`, the joint continuity of `(t, η) ↦ S.a t 0 k η`). **Five of
the six do not need it, and the sixth is not reachable from it either.** Precisely:

* `intD`, `intER`, `intQR` need continuity in time of `EnergyBootstrap.enerFun`,
  `EnergyBootstrap.enerSqFun` and `LandauDamping.dissD` at the solution. All three are finite sums
  of `(weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (S.a t α)).toReal` at one Sobolev
  order each — `σ+1`, `σ+1`, `σ+s/2+1` — and this module proves that function continuous on
  `Set.Ici 0` **at every real order `r`**, by exactly Layer C's dominated-convergence argument run
  in the *time* slot rather than the *increment* slot
  (`Limit.continuousOn_weightedCoeffSq_toReal_of_solution`). The majorant is
  `Limit/GlobalData/Envelope.lean`'s order-free workhorse at the weight radius `lam P 0`, reached
  from the moving radius by `LandauDamping.sobolevGevreyWeight_mono_lam` and
  `LandauDamping.lam_le_lam_zero`; the pointwise limit is `RegProfileSolution.heqn`'s
  `HasDerivAt.continuousAt` again. **No joint measurability in `(t, η)` is used, and no `X_*`
  curve.** In particular this route does **not** go through `LandauDamping.EnerModulus`: it proves
  more than `LandauDamping.continuousOn_enerFun` can (which is pinned at the energy order `σ + 1`,
  so it cannot see `dissD` at all).
* `intI1`, `intI2`, `intER`, `intQR` need `Limit.traceRreg` **measurable** in time. That is
  `Limit.measurable_traceRreg`, from the modewise
  `∀ k, Measurable fun t => densityTrace ε (A t 0) t k`
  — *the same hypothesis item D2 already takes* (`Limit.hI_of_traceRreg`), and the same one Layer
  E6's corollary `GlobalData13.hrhomeas` will eventually discharge. Taking it here rather than
  building E6 keeps D3 at the dependency depth D2 already sits at.
* `intG` needs the forcing measurable in time, and **that cannot be proved from E6 or from anything
  else**: the forcing is a function of an *arbitrary* background family `Bg` and an arbitrary
  density field `b`, about which nothing is known, so no theorem can establish its
  time-measurability without a hypothesis on them. It is therefore taken as the explicit slot
  `hGmeas` (`DEC-P22-forcingG-time-measurability`). What is *not* assumed is the bound: `intG`'s
  size comes from `GlobalData09.forcingPre` itself, whose right-hand side this module majorizes by
  a genuinely continuous function using `hTr` to eliminate `𝖱`. Since the forcing enters only
  through that hypothesis and through its nonnegativity, the clause is proved once at an
  **abstract** `G` (P23 item J2(a)) and instantiated twice — at `Limit.forcingG`, which is the
  landed form, and at `Limit.forcingGQ`, which is what the `GlobalData09` assembly pins.

## The shape of the bound

Every one of the six integrands is nonnegative on the window and dominated there by a function
that is `ContinuousOn (Set.Icc 0 T)`, and `Set.Icc 0 T` is compact — so
`Limit.integrableOn_Ioc_of_le_continuousOn` closes each clause from one measurability fact and one
pointwise inequality. `𝖱` is eliminated from every majorant through
`hTr : 𝖱(t) ≤ C_T·𝖤(t)` — which is `GlobalData09.hTr`, landed at Layer B4/B5 as
`Limit.traceRreg_le_enerFun` — so that the majorants involve only continuous quantities.

## Interval and regime

The forward half-line `Set.Ici 0` for every continuity statement, and the half-open window
`Set.Ioc 0 T` at `0 ≤ T` for every integrability statement, which is `GlobalData09`'s own. The
multi-index range is the truncated `MultiIndex.multiIndexLeDeg d ⌊P.m⌋`, which is
`Limit.RegProfileSolution.heqn`'s (`GATE P20-B` branch (B-γ)). Every `d`, every `ε`, every `W`.

## Source

`IntakeTex/P09_energy_bootstrap_improvement_pedantic.tex`, `ass:P09-M` (the integrability
hypotheses (M) of `thm:P09-master`) and `eq:P09-pointwise` (the majorant `intG` is measured
against).

## Main declarations

* `tsum_eq_toReal_tsum_ofReal` -- a nonnegative real `tsum` is the `toReal` of its `[0,∞]` twin,
  in **both** summability branches.
* `integrableOn_Ioc_of_le_continuousOn` -- the window-integrability criterion used six times.
* `continuous_neg_deriv_lam` -- `−λ̇` is continuous, from its closed form.
* `continuousOn_weightedCoeffSq_toReal_of_solution` -- the order-free time continuity.
* `continuousOn_enerFun_of_solution`, `continuousOn_enerSqFun_of_solution`,
  `continuousOn_dissD_of_solution` -- its three consumers.
* `measurable_traceRreg` -- time-measurability of `𝖱` from the modewise hypothesis.
* `integrable_of_solution_scalars_of_forcing` -- item D3 with the forcing left abstract (P23 item
  J2(a)): the same six clauses at an arbitrary nonnegative measurable `G` majorized by
  `eq:P09-pointwise`. This is the form `GlobalData09.intG` is read at, because the bundle pins the
  forcing at `Limit.forcingGQ` and not at `Limit.forcingG`.
* `integrable_of_solution_scalars` -- item D3: the six clauses, unchanged, as the instance of the
  preceding at `G := Limit.forcingG P W b Bg S.a`.
-/

namespace LandauDamping

namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Two generic helpers -/

/-- **A nonnegative real `tsum` is the `toReal` of its `[0,∞]` twin, unconditionally.**

    ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal   for  f ≥ 0 .

The point is that this needs **no** summability hypothesis: on a non-summable family the real
`tsum` is Mathlib's junk `0` while the `[0,∞]` one is `⊤`, whose `toReal` is `0` as well. That is
what makes it usable as a *measurability* bridge — `Measurable.tsum` has no real
counterpart, precisely because the real `tsum` is discontinuous at the summability boundary, and
this identity routes around that by never leaving `[0,∞]` until the very end.

⚠ **General-purpose.** Nothing here mentions this project; it belongs in `AnalysisBase` next to
the other `ENNReal`/`tsum` bridges and is recorded for promotion as `PROM-P22-tsum-toReal`. It is
written here because the only consumer so far is `Limit.measurable_traceRreg`.

Faithfulness: exact (helper; no source label). -/
theorem tsum_eq_toReal_tsum_ofReal {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal := by
  classical
  by_cases hsum : Summable f
  · rw [← ENNReal.ofReal_tsum_of_nonneg hf hsum, ENNReal.toReal_ofReal (tsum_nonneg hf)]
  · have htop : (∑' i, ENNReal.ofReal (f i)) = ⊤ := by
      by_contra hne
      exact hsum ((ENNReal.summable_toReal hne).congr fun i => ENNReal.toReal_ofReal (hf i))
    rw [tsum_eq_zero_of_not_summable hsum, htop, ENNReal.toReal_top]

/-- **The window-integrability criterion this module uses six times.**

A nonnegative, a.e.-strongly-measurable function on `Set.Ioc 0 T` that is pointwise dominated
there by a function continuous on the **compact** `Set.Icc 0 T` is integrable on the window: the
majorant is bounded (`IsCompact.exists_bound_of_continuousOn`) and the window has finite Lebesgue
measure, so `MeasureTheory.Integrable.mono'` against a constant closes it.

The asymmetry of the two intervals is deliberate and is `GlobalData09`'s own: its integrability
fields are stated on the half-open `Set.Ioc 0 T` (which is `Rho_eps`' window), while compactness —
and hence the bound on the majorant — lives on `Set.Icc 0 T`.

Regime: every `T`, every `f`, every `g`. Faithfulness: exact (helper; no source label). -/
theorem integrableOn_Ioc_of_le_continuousOn {f g : ℝ → ℝ} {T : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) T)))
    (h0 : ∀ τ ∈ Set.Ioc (0 : ℝ) T, 0 ≤ f τ)
    (hle : ∀ τ ∈ Set.Ioc (0 : ℝ) T, f τ ≤ g τ)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntegrableOn f (Set.Ioc 0 T) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc (0 : ℝ) T) volume := by
    refine integrableOn_const (C := C) ?_
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  refine hconst.mono' hf ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
  have hIcc : τ ∈ Set.Icc (0 : ℝ) T := Set.Ioc_subset_Icc_self hτ
  have h1 : ‖f τ‖ = f τ := Real.norm_of_nonneg (h0 τ hτ)
  have h2 : g τ ≤ ‖g τ‖ := le_abs_self (g τ)
  rw [h1]
  exact le_trans (hle τ hτ) (le_trans h2 (hC τ hIcc))

/-! ## `−λ̇` is continuous -/

/-- **`−λ̇` is continuous on all of `ℝ`.**

`LandauDamping.deriv_lam_eq` gives the closed form `λ̇(t) = −(a·δ·⟨t⟩^{−1−a})`, so the derivative
is a constant times a real power of the Japanese bracket and continuity is immediate. The landed
facts about `deriv (lam P)` are all *pointwise* (`deriv_lam_nonpos'`, `neg_deriv_lam_ge`); this is
the first statement about it as a function, and `GlobalData09.intD` is what needs it.

Regime: every `d`, every `P`, every real `t`. Faithfulness: exact (helper; no source label). -/
theorem continuous_neg_deriv_lam (P : LDParameters d) :
    Continuous fun t : ℝ => -deriv (lam P) t := by
  have hrw : (fun t : ℝ => -deriv (lam P) t)
      = fun t : ℝ => P.a * P.delta * jbr t ^ (-1 - P.a) := by
    funext t
    rw [deriv_lam_eq, neg_neg]
  rw [hrw]
  exact continuous_const.mul (continuous_jbr.rpow_const fun t => Or.inl (jbr_pos t).ne')

/-! ## The order-free time continuity of the weighted coefficient square -/

/-- **The Gevrey-weighted coefficient square of a `Limit.RegProfileSolution` is continuous in
time, at every Sobolev order.**

    t ↦ 𝓜_{Ψ_{r, λ(t), s}}(a_α(t))   is continuous on  Set.Ici 0,  for every real `r` .

This is the analytic engine of item D3: `EnergyBootstrap.enerFun`, `EnergyBootstrap.enerSqFun` and
`LandauDamping.dissD` are finite sums of this function at `r = P.sigma + 1`, `r = P.sigma + 1` and
`r = P.sigma + P.s / 2 + 1`, so one statement serves all three.

## Why the order must be free, and why `EnerModulus` cannot do this

`LandauDamping.continuousOn_enerFun` derives the continuity of `𝖤` from
`LandauDamping.EnerModulus`, but `EnerModulus` is a statement about the `𝖡`-surrogate norm at the
**energy** order `σ + 1` alone. `dissD` sits at `σ + s/2 + 1`, one half-power of `s` *above* it, so
no modulus of continuity in the `𝖡` norm controls it. Freeing the order and running the argument
directly at the solution is what covers all three; at `r = σ + 1` this reproves what Layer C's
route gives, from strictly less input (no `hmeas`/`hfin` bundle, only `S` and the envelope).

## The argument

Dominated convergence in the coefficient variable `p = (k, η)`, against
`CylinderFourier.coeffMeasure d d`, exactly as Layer C's `Limit.enerModulus_of_solution` — but with
the *time* moving inside the integrand rather than an increment:

* the pointwise limit is the product of two continuities, the weight's in `t` (through
  `LandauDamping.continuous_lam`, the radius being the only place `t` enters the weight) and the
  coefficient's (`RegProfileSolution.heqn`'s `HasDerivAt.continuousAt`, two-sided);
* the majorant is `K·e^{−((λ'−λ(0))/2)⟨k,η⟩^{s}}` from
  `Limit.exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class` at the **fixed** weight
  radius
  `lam P 0`, reached from the moving `lam P t` by `LandauDamping.sobolevGevreyWeight_mono_lam` and
  `LandauDamping.lam_le_lam_zero` — this is the one place `0 ≤ t` is spent;
* `Filter.tendsto_iff_seq_tendsto` reduces the filter statement to sequences (the a.e. form of
  dominated convergence is `ℕ`-indexed while `RegProfileSolution.hmeas` gives only
  `AEStronglyMeasurable`), and the test sequence is clamped into the window `[0, t₀+1]` exactly as
  Layer C does.

`hgev` is the same **window-uniform** Gevrey envelope Layer C takes — one radius and one constant
per compact forward window, bound outside the time quantifier — for the reason
`DEC-P22-layerA-gevrey-constant-graded` records: Layer A's constant is `tau`-graded and no
`tau`-uniform one is attainable.

Interval and regime: `Set.Ici (0 : ℝ)`; every real order `r` (**no sign condition**), every `d`,
every `ε`, every `W`, every `α` of the truncated range.

Faithfulness: exact (helper; no source label). -/
theorem continuousOn_weightedCoeffSq_toReal_of_solution (P : LDParameters d) (r : ℝ) {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α))
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    ContinuousOn (fun t : ℝ =>
      (weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s)
        (mixedCoeffUncurry (S.a t α))).toReal) (Set.Ici 0) := by
  have hs0 : (0 : ℝ) < P.s := s_pos P
  have hlam0 : (0 : ℝ) ≤ lam P 0 := (lam_pos P 0).le
  -- the integrand is a.e.-measurable at every time
  have hAE : ∀ t : ℝ, AEMeasurable (fun p : CoeffIndex d d =>
      ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s p.1 p.2 ^ 2
        * ‖mixedCoeffUncurry (S.a t α) p‖ ^ 2)) (coeffMeasure d d) := by
    intro t
    have hPsiU : Measurable fun p : CoeffIndex d d =>
        sobolevGevreyWeight r (lam P t) P.s p.1 p.2 :=
      measurable_weight_uncurry fun k => measurable_sobolevGevreyWeight r (lam P t) P.s k
    exact (((hPsiU.pow_const 2).aemeasurable).mul
      (((S.hmeas t α).norm.aemeasurable).pow_const 2)).ennreal_ofReal
  -- the functional as one lower Lebesgue integral against `coeffMeasure`
  have hWeq : ∀ t : ℝ,
      weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s) (mixedCoeffUncurry (S.a t α))
        = ∫⁻ p, ENNReal.ofReal (sobolevGevreyWeight r (lam P t) P.s p.1 p.2 ^ 2
            * ‖mixedCoeffUncurry (S.a t α) p‖ ^ 2) ∂(coeffMeasure d d) := by
    intro t
    rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
        (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le),
      lintegral_coeffMeasure_eq_tsum_lintegral (hAE t)]
  -- the weight depends on the time through the radius alone, continuously
  have hwcont : ∀ p : CoeffIndex d d,
      Continuous fun t : ℝ => sobolevGevreyWeight r (lam P t) P.s p.1 p.2 := by
    intro p
    have h : Continuous fun t : ℝ =>
        mixedBracket p.1 p.2 ^ r * Real.exp (lam P t * mixedBracket p.1 p.2 ^ P.s) :=
      continuous_const.mul (((continuous_lam P).mul continuous_const).rexp)
    exact h
  intro t₀ ht₀
  -- the window `[0, t₀ + 1]`, on which one radius and one constant serve
  obtain ⟨lam', G, hlam', hGb⟩ := hgev (t₀ + 1)
  have ht₀' : t₀ ∈ Set.Icc (0 : ℝ) (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hwnd : Set.Icc (0 : ℝ) (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ici (0 : ℝ)) := by
    have h1 : Set.Iic (t₀ + 1) ∈ nhds t₀ := Iic_mem_nhds (by linarith)
    have h2 : Set.Ici (0 : ℝ) ∩ Set.Iic (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ici (0 : ℝ)) :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h1)
    rwa [Set.Ici_inter_Iic] at h2
  obtain ⟨K, hK0, hK⟩ :=
    exists_sq_sobolevGevreyWeight_gevBound_sameExponent_exp_le_class P (r := r) hlam' G
  -- the dominating function, and its finite mass
  have hbndmeas : AEMeasurable (fun p : CoeffIndex d d =>
      ENNReal.ofReal (K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s))))
      (coeffMeasure d d) := by
    have hb : ∀ k : LatticeVec d, Measurable fun η : EuclideanSpace ℝ (Fin d) =>
        K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket k η ^ P.s)) := by
      intro k
      exact (Measurable.exp (((continuous_mixedBracket_rpow P.s k).measurable.const_mul
        ((lam' - lam P 0) / 2)).neg)).const_mul K
    exact (measurable_weight_uncurry hb).ennreal_ofReal.aemeasurable
  have hbndfin : ∫⁻ p : CoeffIndex d d,
      ENNReal.ofReal (K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s)))
      ∂(coeffMeasure d d) ≠ ⊤ := by
    rw [lintegral_coeffMeasure_eq_tsum_lintegral hbndmeas]
    exact tsum_lintegral_ofReal_exp_neg_mixedBracket_ne_top (d := d) hK0 (by linarith) hs0
  -- the domination, uniform on the window: the moving radius is beaten by `lam P 0`
  have hdom : ∀ t ∈ Set.Icc (0 : ℝ) (t₀ + 1), ∀ p : CoeffIndex d d,
      sobolevGevreyWeight r (lam P t) P.s p.1 p.2 ^ 2
          * ‖mixedCoeffUncurry (S.a t α) p‖ ^ 2
        ≤ K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s)) := by
    intro t ht p
    refine le_trans ?_ (hK _ (hGb t ht α hα) p.1 p.2)
    have hmono := sobolevGevreyWeight_mono_lam (lam_le_lam_zero P ht.1) r P.s p.1 p.2
    have h0 := (sobolevGevreyWeight_pos r (lam P t) P.s p.1 p.2).le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hmono 2) (sq_nonneg _)
  have hfin0 : weightedCoeffSq (sobolevGevreyWeight r (lam P t₀) P.s)
      (mixedCoeffUncurry (S.a t₀ α)) ≠ ⊤ :=
    weightedCoeffSq_ne_top_of_gevBound_sameExponent P (r := r)
      (lt_of_le_of_lt (lam_le_lam_zero P ht₀) hlam') (hGb t₀ ht₀' α hα)
  -- the filter statement, reduced to sequences
  change Filter.Tendsto (fun t : ℝ =>
      (weightedCoeffSq (sobolevGevreyWeight r (lam P t) P.s)
        (mixedCoeffUncurry (S.a t α))).toReal)
    (nhdsWithin t₀ (Set.Ici (0 : ℝ)))
    (nhds ((weightedCoeffSq (sobolevGevreyWeight r (lam P t₀) P.s)
      (mixedCoeffUncurry (S.a t₀ α))).toReal))
  rw [Filter.tendsto_iff_seq_tendsto]
  intro x hx
  have hxw : ∀ᶠ n in Filter.atTop, x n ∈ Set.Icc (0 : ℝ) (t₀ + 1) := hx hwnd
  -- clamp the test sequence into the window, which costs nothing in the limit
  set y : ℕ → ℝ := fun n => if x n ∈ Set.Icc (0 : ℝ) (t₀ + 1) then x n else t₀ with hydef
  have hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) (t₀ + 1) := by
    intro n
    rw [hydef]
    dsimp only
    split_ifs with h
    · exact h
    · exact ht₀'
  have hyx : ∀ᶠ n in Filter.atTop, y n = x n := by
    filter_upwards [hxw] with n hn
    rw [hydef]
    dsimp only
    rw [if_pos hn]
  have hy0 : Filter.Tendsto y Filter.atTop (nhds t₀) :=
    (hx.mono_right nhdsWithin_le_nhds).congr' (hyx.mono fun n hn => hn.symm)
  have hDCT := MeasureTheory.tendsto_lintegral_of_dominated_convergence'
    (μ := coeffMeasure d d)
    (F := fun n p => ENNReal.ofReal (sobolevGevreyWeight r (lam P (y n)) P.s p.1 p.2 ^ 2
      * ‖mixedCoeffUncurry (S.a (y n) α) p‖ ^ 2))
    (f := fun p => ENNReal.ofReal (sobolevGevreyWeight r (lam P t₀) P.s p.1 p.2 ^ 2
      * ‖mixedCoeffUncurry (S.a t₀ α) p‖ ^ 2))
    (fun p => ENNReal.ofReal (K * Real.exp (-((lam' - lam P 0) / 2 * mixedBracket p.1 p.2 ^ P.s))))
    (fun n => hAE (y n))
    (fun n => Filter.Eventually.of_forall fun p =>
      ENNReal.ofReal_le_ofReal (hdom (y n) (hy n) p))
    hbndfin ?_
  · have hE : Filter.Tendsto (fun n => weightedCoeffSq
        (sobolevGevreyWeight r (lam P (y n)) P.s) (mixedCoeffUncurry (S.a (y n) α)))
        Filter.atTop (nhds (weightedCoeffSq (sobolevGevreyWeight r (lam P t₀) P.s)
          (mixedCoeffUncurry (S.a t₀ α)))) := by
      rw [hWeq t₀]
      exact hDCT.congr fun n => (hWeq (y n)).symm
    have hgoal_y := (ENNReal.tendsto_toReal hfin0).comp hE
    refine hgoal_y.congr' ?_
    filter_upwards [hyx] with n hn
    simp only [Function.comp_apply, hn]
  · refine Filter.Eventually.of_forall fun p => ?_
    have hcts : ContinuousAt (fun s => S.a s α p.1 p.2) t₀ :=
      (S.heqn t₀ ht₀ α hα p.1 p.2).continuousAt
    have hac : Filter.Tendsto (fun n => S.a (y n) α p.1 p.2) Filter.atTop
        (nhds (S.a t₀ α p.1 p.2)) := hcts.tendsto.comp hy0
    have hwc : Filter.Tendsto (fun n => sobolevGevreyWeight r (lam P (y n)) P.s p.1 p.2)
        Filter.atTop (nhds (sobolevGevreyWeight r (lam P t₀) P.s p.1 p.2)) :=
      ((hwcont p).tendsto t₀).comp hy0
    have hprod : Filter.Tendsto (fun n =>
        sobolevGevreyWeight r (lam P (y n)) P.s p.1 p.2 ^ 2
          * ‖S.a (y n) α p.1 p.2‖ ^ 2) Filter.atTop
        (nhds (sobolevGevreyWeight r (lam P t₀) P.s p.1 p.2 ^ 2
          * ‖S.a t₀ α p.1 p.2‖ ^ 2)) :=
      (hwc.pow 2).mul (hac.norm.pow 2)
    exact ENNReal.tendsto_ofReal hprod

/-! ## The three continuous scalars -/

/-- **`𝖤` is continuous on the forward half-line at the constructed solution.**

`EnergyBootstrap.enerFun` is, definitionally, the finite sum over `|α| ≤ ⌊m⌋` of
`Real.sqrt` of the previous theorem's function at the energy order `P.sigma + 1`
(`LandauDamping.gevreyNormB_def` is `rfl`), so this is one `Finset` sum of continuous functions.

Interval and regime: `Set.Ici (0 : ℝ)`; every `d`, every `ε`, every `W`.

Faithfulness: exact (helper; no source label). -/
theorem continuousOn_enerFun_of_solution (P : LDParameters d) {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    ContinuousOn (EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)))
      (Set.Ici 0) := by
  have hrw : EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α))
      = fun t : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          Real.sqrt (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry (S.a t α))).toReal := rfl
  rw [hrw]
  refine continuousOn_finsetSum _ fun α hα => ?_
  exact Real.continuous_sqrt.comp_continuousOn
    (continuousOn_weightedCoeffSq_toReal_of_solution P (P.sigma + 1) S hgev hα)

/-- **`𝖰` is continuous on the forward half-line at the constructed solution.**

`EnergyBootstrap.enerSqFun` is the sum of the *squares* of the same surrogate norms, and
`(√x)² = x` on the nonnegative `ENNReal.toReal`, so the `Real.sqrt` of the previous corollary
cancels and this is a sum of the order-`σ+1` functions themselves.

Interval and regime: `Set.Ici (0 : ℝ)`; every `d`, every `ε`, every `W`.

Faithfulness: exact (helper; no source label). -/
theorem continuousOn_enerSqFun_of_solution (P : LDParameters d) {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    ContinuousOn (EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)))
      (Set.Ici 0) := by
  have hrw : EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α))
      = fun t : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
            (mixedCoeffUncurry (S.a t α))).toReal := by
    funext t
    rw [EnergyBootstrap.enerSqFun]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [gevreyNormB_def, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hrw]
  refine continuousOn_finsetSum _ fun α hα => ?_
  exact continuousOn_weightedCoeffSq_toReal_of_solution P (P.sigma + 1) S hgev hα

/-- **`𝖣` is continuous on the forward half-line at the constructed solution.**

`LandauDamping.dissD` is definitionally the same finite sum at the **dissipation** Sobolev order
`P.sigma + P.s / 2 + 1`. This is the corollary that forces the order to be free in
`Limit.continuousOn_weightedCoeffSq_toReal_of_solution`: the dissipation order is one half-power
of `P.s` above the energy order, so `LandauDamping.EnerModulus` — a statement about the `𝖡`
norm at order `σ + 1` alone — controls nothing here, and
`LandauDamping.continuousOn_enerFun` has no dissipation counterpart.

Interval and regime: `Set.Ici (0 : ℝ)`; every `d`, every `ε`, every `W`.

Faithfulness: exact (helper; no source label). -/
theorem continuousOn_dissD_of_solution (P : LDParameters d) {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α)) :
    ContinuousOn (dissD P (fun τ α => mixedCoeffUncurry (S.a τ α))) (Set.Ici 0) := by
  have hrw : dissD P (fun τ α => mixedCoeffUncurry (S.a τ α))
      = fun t : ℝ => ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (weightedCoeffSq (sobolevGevreyWeight (P.sigma + P.s / 2 + 1) (lam P t) P.s)
            (mixedCoeffUncurry (S.a t α))).toReal := rfl
  rw [hrw]
  refine continuousOn_finsetSum _ fun α hα => ?_
  exact continuousOn_weightedCoeffSq_toReal_of_solution P (P.sigma + P.s / 2 + 1) S hgev hα

/-! ## `𝖱` is measurable in time -/

/-- **`Limit.traceRreg` is measurable in time**, from the modewise measurability of the
regularized trace alone.

`𝖱` is a `Real.sqrt` of a real `tsum` over the punctured lattice, and the real `tsum` is
discontinuous at the summability boundary — `Measurable.tsum` has no real counterpart for
exactly that reason. `Limit.tsum_eq_toReal_tsum_ofReal` routes around it: the sum is the `toReal`
of its `[0,∞]` twin in **both** branches, and the `[0,∞]` sum of modewise-measurable terms is
measurable because the mode index is countable. The weight's time-dependence is continuous through
two slots at once, the radius `lam P t` and the streaming line `t • k`.

This is the hypothesis slot item D2 (`Limit.hI_of_traceRreg`) already takes, in the same shape,
and the one P22 Layer E6's corollary `GlobalData13.hrhomeas` is to discharge.

Regime: every `d`, every `P`, every `ε`, every family. Faithfulness: exact (helper). -/
theorem measurable_traceRreg (P : LDParameters d) (ε : ℝ)
    (A : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ k : LatticeVec d, Measurable fun t : ℝ => densityTrace ε (A t 0) t k) :
    Measurable (traceRreg P ε A) := by
  have hline : ∀ k : LatticeVec d, Continuous fun t : ℝ => t • latticeToEuclidean k :=
    fun k => continuous_id.smul continuous_const
  have hw : ∀ k : LatticeVec d, Continuous fun t : ℝ =>
      sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k) := by
    intro k
    have h1 : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) ^ P.s :=
      (continuous_mixedBracket_rpow P.s k).comp (hline k)
    have h2 : Continuous fun t : ℝ => mixedBracket k (t • latticeToEuclidean k) ^ P.sigma :=
      (continuous_mixedBracket_rpow P.sigma k).comp (hline k)
    have h : Continuous fun t : ℝ =>
        mixedBracket k (t • latticeToEuclidean k) ^ P.sigma
          * Real.exp (lam P t * mixedBracket k (t • latticeToEuclidean k) ^ P.s) :=
      h2.mul (((continuous_lam P).mul h1).rexp)
    exact h
  have hterm : ∀ k : {k : LatticeVec d // k ≠ 0},
      Measurable fun t : ℝ => ENNReal.ofReal
        ((sobolevGevreyWeight P.sigma (lam P t) P.s k.1 (t • latticeToEuclidean k.1)
          * ‖densityTrace ε (A t 0) t k.1‖) ^ 2) :=
    fun k => (((hw k.1).measurable.mul (hmeas k.1).norm).pow_const 2).ennreal_ofReal
  have hrw : traceRreg P ε A = fun t : ℝ => Real.sqrt
      ((∑' k : {k : LatticeVec d // k ≠ 0}, ENNReal.ofReal
        ((sobolevGevreyWeight P.sigma (lam P t) P.s k.1 (t • latticeToEuclidean k.1)
          * ‖densityTrace ε (A t 0) t k.1‖) ^ 2)).toReal) := by
    funext t
    rw [traceRreg_eq, punctStreamNormA]
    congr 1
    exact tsum_eq_toReal_tsum_ofReal fun k => sq_nonneg _
  rw [hrw]
  exact Real.continuous_sqrt.measurable.comp
    (ENNReal.measurable_toReal.comp (Measurable.tsum hterm))

/-! ## Item D3 — the six clauses -/

/-- **P22 item D3, generalized over the forcing (P23 item J2(a), GATE P23-C branch (C-i)).**

`GlobalData09`'s six integrability clauses at the constructed solution, with the sixth stated at an
**abstract** `G : ℝ → ℝ` rather than at the pinned `Limit.forcingG P W b Bg S.a`.

⚠ **Why the generalization is needed and why it is free.** `DEC-P22-quadratic-forcing-constants`
pins `GlobalData09.G` at `Limit.forcingGQ`, whose second summand pairs against
`Limit.regQuadMoment` where `Limit.forcingG`'s pairs against
`Limit.commCoeffW (symbolB P t) t E (A t α)` — **different functions**, so the landed form did not
supply `intG` for the pinning the endgame uses. The proof body reads the forcing at exactly two
places, `Limit.forcingG_nonneg` and the hypothesis `hpre` (checked by reading it, not from a plan —
`run_acceleration.md` §8.1), so replacing it by `G` costs one extra hypothesis `hGnn` and nothing
else. The five `G`-free conjuncts are untouched, and the landed `forcingG` form is re-derived below
as the instance, so **no statement is lost** (`DEC-P23-intG-generalization`).

Interval and regime: as the landed form — `Set.Ioc 0 T` at `0 ≤ T`, the truncated range; every `d`,
every `ε`, every `W`.

Faithfulness: exact — a strict generalization of item D3; `ass:P09-M`'s six integrands. -/
theorem integrable_of_solution_scalars_of_forcing (P : LDParameters d) {ε : ℝ}
    {W : LatticeVec d → ℂ} (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α))
    (hrho : ∀ k : LatticeVec d, Measurable fun t : ℝ => densityTrace ε (S.a t 0) t k)
    {CT : ℝ}
    (hTr : ∀ t ∈ Set.Ici (0 : ℝ), traceRreg P ε S.a t
      ≤ CT * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t)
    (G : ℝ → ℝ) {Cstar Csharp Cflat kap : ℝ}
    (hCstar : 0 ≤ Cstar) (hCsharp : 0 ≤ Csharp) (hCflat : 0 ≤ Cflat)
    (hGnn : ∀ t : ℝ, 0 ≤ G t)
    (hGmeas : Measurable fun t : Set.Ici (0 : ℝ) => G t)
    (hpre : ∀ t ∈ Set.Ici (0 : ℝ),
      2 * G t
        ≤ 2 * Cstar * jbr t * traceRreg P ε S.a t
            * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
          + 2 * Csharp * jbr t ^ (2 : ℝ) * traceRreg P ε S.a t
            * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
          + 2 * (Cflat * lam P t * jbr t ^ (2 - kap) * traceRreg P ε S.a t)
            * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) t) :
    (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ * traceRreg P ε S.a τ) (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * traceRreg P ε S.a τ) (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => (-deriv (lam P) τ)
          * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ) (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ * traceRreg P ε S.a τ
          * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ)
          (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * traceRreg P ε S.a τ
          * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ)
          (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T → IntegrableOn G (Set.Ioc 0 T) volume) := by
  set fc : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ :=
    fun τ α => mixedCoeffUncurry (S.a τ α) with hfcdef
  have hEc : ContinuousOn (EnergyBootstrap.enerFun P fc) (Set.Ici 0) :=
    continuousOn_enerFun_of_solution P S hgev
  have hQc : ContinuousOn (EnergyBootstrap.enerSqFun P fc) (Set.Ici 0) :=
    continuousOn_enerSqFun_of_solution P S hgev
  have hDc : ContinuousOn (dissD P fc) (Set.Ici 0) := continuousOn_dissD_of_solution P S hgev
  have hRm : Measurable (traceRreg P ε S.a) := measurable_traceRreg P ε S.a hrho
  have hjbrp : ∀ t : ℝ, (0 : ℝ) ≤ jbr t := fun t => (jbr_pos t).le
  have hjbr2 : Continuous fun t : ℝ => jbr t ^ (2 : ℝ) :=
    continuous_jbr.rpow_const fun t => Or.inl (jbr_pos t).ne'
  have hjbrk : Continuous fun t : ℝ => jbr t ^ (2 - kap) :=
    continuous_jbr.rpow_const fun t => Or.inl (jbr_pos t).ne'
  have hjbr2p : ∀ t : ℝ, (0 : ℝ) ≤ jbr t ^ (2 : ℝ) :=
    fun t => Real.rpow_nonneg (jbr_pos t).le _
  have hjbrkp : ∀ t : ℝ, (0 : ℝ) ≤ jbr t ^ (2 - kap) :=
    fun t => Real.rpow_nonneg (jbr_pos t).le _
  have hEnn : ∀ t : ℝ, (0 : ℝ) ≤ EnergyBootstrap.enerFun P fc t :=
    fun t => EnergyBootstrap.enerFun_nonneg P fc t
  have hQnn : ∀ t : ℝ, (0 : ℝ) ≤ EnergyBootstrap.enerSqFun P fc t :=
    fun t => EnergyBootstrap.enerSqFun_nonneg P fc t
  have hDnn : ∀ t : ℝ, (0 : ℝ) ≤ dissD P fc t := fun t => dissD_nonneg P fc t
  have hRnn : ∀ t : ℝ, (0 : ℝ) ≤ traceRreg P ε S.a t := traceRreg_nonneg P ε S.a
  have hIoc : ∀ T : ℝ, Set.Ioc (0 : ℝ) T ⊆ Set.Ici 0 := fun T τ hτ => le_of_lt hτ.1
  have hIcc : ∀ T : ℝ, Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun T => Set.Icc_subset_Ici_self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `intI1` : `⟨τ⟩𝖱 ≤ ⟨τ⟩·C_T𝖤`
    intro T hT
    refine integrableOn_Ioc_of_le_continuousOn
      (g := fun τ => jbr τ * (CT * EnergyBootstrap.enerFun P fc τ))
      (continuous_jbr.measurable.mul hRm).aestronglyMeasurable
      (fun τ _ => mul_nonneg (hjbrp τ) (hRnn τ))
      (fun τ hτ => mul_le_mul_of_nonneg_left (hTr τ (hIoc T hτ)) (hjbrp τ)) ?_
    exact continuous_jbr.continuousOn.mul (continuousOn_const.mul (hEc.mono (hIcc T)))
  · -- `intI2` : `⟨τ⟩²𝖱 ≤ ⟨τ⟩²·C_T𝖤`
    intro T hT
    refine integrableOn_Ioc_of_le_continuousOn
      (g := fun τ => jbr τ ^ (2 : ℝ) * (CT * EnergyBootstrap.enerFun P fc τ))
      (hjbr2.measurable.mul hRm).aestronglyMeasurable
      (fun τ _ => mul_nonneg (hjbr2p τ) (hRnn τ))
      (fun τ hτ => mul_le_mul_of_nonneg_left (hTr τ (hIoc T hτ)) (hjbr2p τ)) ?_
    exact hjbr2.continuousOn.mul (continuousOn_const.mul (hEc.mono (hIcc T)))
  · -- `intD` : the integrand is itself continuous on the window
    intro T hT
    refine integrableOn_Ioc_of_le_continuousOn
      (g := fun τ => (-deriv (lam P) τ) * dissD P fc τ) ?_ ?_ (fun τ _ => le_rfl) ?_
    · exact ((continuous_neg_deriv_lam P).continuousOn.mul
        (hDc.mono (hIoc T))).aestronglyMeasurable measurableSet_Ioc
    · exact fun τ _ => mul_nonneg (neg_nonneg.mpr (deriv_lam_nonpos' P τ)) (hDnn τ)
    · exact (continuous_neg_deriv_lam P).continuousOn.mul (hDc.mono (hIcc T))
  · -- `intER` : `⟨τ⟩𝖱𝖤 ≤ ⟨τ⟩·C_T𝖤·𝖤`
    intro T hT
    have hmeasf : AEStronglyMeasurable
        (fun τ => jbr τ * traceRreg P ε S.a τ * EnergyBootstrap.enerFun P fc τ)
        (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      (continuous_jbr.measurable.mul hRm).aestronglyMeasurable.mul
        ((hEc.mono (hIoc T)).aestronglyMeasurable measurableSet_Ioc)
    refine integrableOn_Ioc_of_le_continuousOn
      (g := fun τ => jbr τ * (CT * EnergyBootstrap.enerFun P fc τ)
        * EnergyBootstrap.enerFun P fc τ)
      hmeasf (fun τ _ => mul_nonneg (mul_nonneg (hjbrp τ) (hRnn τ)) (hEnn τ))
      (fun τ hτ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hTr τ (hIoc T hτ)) (hjbrp τ)) (hEnn τ)) ?_
    exact (continuous_jbr.continuousOn.mul
      (continuousOn_const.mul (hEc.mono (hIcc T)))).mul (hEc.mono (hIcc T))
  · -- `intQR` : `⟨τ⟩²𝖱𝖰 ≤ ⟨τ⟩²·C_T𝖤·𝖰`
    intro T hT
    have hmeasf : AEStronglyMeasurable
        (fun τ => jbr τ ^ (2 : ℝ) * traceRreg P ε S.a τ * EnergyBootstrap.enerSqFun P fc τ)
        (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      (hjbr2.measurable.mul hRm).aestronglyMeasurable.mul
        ((hQc.mono (hIoc T)).aestronglyMeasurable measurableSet_Ioc)
    refine integrableOn_Ioc_of_le_continuousOn
      (g := fun τ => jbr τ ^ (2 : ℝ) * (CT * EnergyBootstrap.enerFun P fc τ)
        * EnergyBootstrap.enerSqFun P fc τ)
      hmeasf (fun τ _ => mul_nonneg (mul_nonneg (hjbr2p τ) (hRnn τ)) (hQnn τ))
      (fun τ hτ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hTr τ (hIoc T hτ)) (hjbr2p τ)) (hQnn τ)) ?_
    exact (hjbr2.continuousOn.mul
      (continuousOn_const.mul (hEc.mono (hIcc T)))).mul (hQc.mono (hIcc T))
  · -- `intG` : `𝖦` is measured against `GlobalData09.forcingPre`, with `𝖱` eliminated by `hTr`
    intro T hT
    have hGmeasIoc : AEStronglyMeasurable G (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
      have hclamp : Measurable (fun τ : ℝ =>
          (⟨max τ 0, le_max_right τ 0⟩ : Set.Ici (0 : ℝ))) :=
        (measurable_id.max measurable_const).subtype_mk
      have hambient : AEStronglyMeasurable (fun τ : ℝ => G (max τ 0)) volume :=
        (hGmeas.comp hclamp).aestronglyMeasurable
      refine hambient.restrict.congr ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun τ hτ => ?_)
      simp only [max_eq_left (le_of_lt hτ.1)]
    refine integrableOn_Ioc_of_le_continuousOn
      (g := fun τ => Cstar * jbr τ * (CT * EnergyBootstrap.enerFun P fc τ)
          * EnergyBootstrap.enerFun P fc τ
        + Csharp * jbr τ ^ (2 : ℝ) * (CT * EnergyBootstrap.enerFun P fc τ)
          * EnergyBootstrap.enerSqFun P fc τ
        + Cflat * lam P τ * jbr τ ^ (2 - kap) * (CT * EnergyBootstrap.enerFun P fc τ)
          * dissD P fc τ)
      hGmeasIoc
      (fun τ _ => hGnn τ) ?_ ?_
    · intro τ hτ
      have hτ0 : τ ∈ Set.Ici (0 : ℝ) := hIoc T hτ
      have hTr' := hTr τ hτ0
      have hb1 : 2 * Cstar * jbr τ * traceRreg P ε S.a τ * EnergyBootstrap.enerFun P fc τ
          ≤ 2 * Cstar * jbr τ * (CT * EnergyBootstrap.enerFun P fc τ)
            * EnergyBootstrap.enerFun P fc τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTr'
          (mul_nonneg (mul_nonneg (by norm_num) hCstar) (hjbrp τ))) (hEnn τ)
      have hb2 : 2 * Csharp * jbr τ ^ (2 : ℝ) * traceRreg P ε S.a τ
            * EnergyBootstrap.enerSqFun P fc τ
          ≤ 2 * Csharp * jbr τ ^ (2 : ℝ) * (CT * EnergyBootstrap.enerFun P fc τ)
            * EnergyBootstrap.enerSqFun P fc τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTr'
          (mul_nonneg (mul_nonneg (by norm_num) hCsharp) (hjbr2p τ))) (hQnn τ)
      have hinner : Cflat * lam P τ * jbr τ ^ (2 - kap) * traceRreg P ε S.a τ
          ≤ Cflat * lam P τ * jbr τ ^ (2 - kap) * (CT * EnergyBootstrap.enerFun P fc τ) :=
        mul_le_mul_of_nonneg_left hTr'
          (mul_nonneg (mul_nonneg hCflat (lam_pos P τ).le) (hjbrkp τ))
      have hb3 : 2 * (Cflat * lam P τ * jbr τ ^ (2 - kap) * traceRreg P ε S.a τ)
            * dissD P fc τ
          ≤ 2 * (Cflat * lam P τ * jbr τ ^ (2 - kap)
            * (CT * EnergyBootstrap.enerFun P fc τ)) * dissD P fc τ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2)) (hDnn τ)
      have hp := hpre τ hτ0
      linarith
    · have hEcc := hEc.mono (hIcc T)
      have hQcc := hQc.mono (hIcc T)
      have hDcc := hDc.mono (hIcc T)
      refine ContinuousOn.add (ContinuousOn.add ?_ ?_) ?_
      · exact ((continuousOn_const.mul continuous_jbr.continuousOn).mul
          (continuousOn_const.mul hEcc)).mul hEcc
      · exact ((continuousOn_const.mul hjbr2.continuousOn).mul
          (continuousOn_const.mul hEcc)).mul hQcc
      · exact (((continuousOn_const.mul (continuous_lam P).continuousOn).mul
          hjbrk.continuousOn).mul (continuousOn_const.mul hEcc)).mul hDcc

/-- **P22 item D3 — `GlobalData09`'s six integrability clauses at the constructed solution.**

The landed statement, **unchanged**: it is now the instance of
`Limit.integrable_of_solution_scalars_of_forcing` at `G := Limit.forcingG P W b Bg S.a`, whose
nonnegativity slot is `Limit.forcingG_nonneg` (P23 item J2(a), GATE P23-C branch (C-i);
`DEC-P23-intG-generalization`). Nothing about this theorem's hypotheses or conclusion moved. -/
theorem integrable_of_solution_scalars (P : LDParameters d) {ε : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P ε W)
    (hgev : ∀ T : ℝ, ∃ lam' G : ℝ, lam P 0 < lam' ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        GevBound lam' P.s G (S.a t α))
    (hrho : ∀ k : LatticeVec d, Measurable fun t : ℝ => densityTrace ε (S.a t 0) t k)
    {CT : ℝ}
    (hTr : ∀ t ∈ Set.Ici (0 : ℝ), traceRreg P ε S.a t
      ≤ CT * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t)
    (b : ℝ → MixedCoeffField d d) (Bg : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    {Cstar Csharp Cflat kap : ℝ}
    (hCstar : 0 ≤ Cstar) (hCsharp : 0 ≤ Csharp) (hCflat : 0 ≤ Cflat)
    (hGmeas : Measurable (forcingG P W b Bg S.a))
    (hpre : ∀ t ∈ Set.Ici (0 : ℝ),
      2 * forcingG P W b Bg S.a t
        ≤ 2 * Cstar * jbr t * traceRreg P ε S.a t
            * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
          + 2 * Csharp * jbr t ^ (2 : ℝ) * traceRreg P ε S.a t
            * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) t
          + 2 * (Cflat * lam P t * jbr t ^ (2 - kap) * traceRreg P ε S.a t)
            * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) t) :
    (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ * traceRreg P ε S.a τ) (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * traceRreg P ε S.a τ) (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => (-deriv (lam P) τ)
          * dissD P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ) (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ * traceRreg P ε S.a τ
          * EnergyBootstrap.enerFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ)
          (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (fun τ => jbr τ ^ (2 : ℝ) * traceRreg P ε S.a τ
          * EnergyBootstrap.enerSqFun P (fun τ α => mixedCoeffUncurry (S.a τ α)) τ)
          (Set.Ioc 0 T) volume)
      ∧ (∀ T : ℝ, 0 ≤ T →
        IntegrableOn (forcingG P W b Bg S.a) (Set.Ioc 0 T) volume) :=
  integrable_of_solution_scalars_of_forcing P S hgev hrho hTr (forcingG P W b Bg S.a)
    hCstar hCsharp hCflat (forcingG_nonneg P W b Bg S.a)
      (hGmeas.comp continuous_subtype_val.measurable) hpre

end

end Limit

end LandauDamping
