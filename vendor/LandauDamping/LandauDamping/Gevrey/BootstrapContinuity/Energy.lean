import LandauDamping.Gevrey.BootstrapContinuity.Modulus
import LandauDamping.Gevrey.EnergyBootstrap.Instantiation
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSqMinkowski
import AnalysisBase.Analysis.RunningSup

/-!
# Continuity and monotonicity of the energy bootstrap quantity `Ener_ε`

P14 `lem:P14-pointwise-cont`, `cor:P14-g-cont`, `cor:P14-Ener-cont`, and the nondecreasing clause
of `def:P14-quantities` on the energy side.

## The two halves of `lem:P14-pointwise-cont`

The source splits `|g_α(t) − g_α(t₀)| ≤ I(t) + II(t)` where `II` moves only the **symbol** `𝖡`
and `I` moves only the **field** `v^α f_ε`. Those two halves are separated here as well:

* `continuousOn_gevreyNormB_fixed` is `II(t) → 0` — the coefficient field is *fixed* and only the
  Gevrey radius `λ(t)` inside the weight moves. This is pure dominated convergence on
  `coeffMeasure d d`, with the source's own dominating function: since `λ` is nonincreasing,
  `𝖡(t,k,η) ≤ 𝖡(0,k,η)` for `0 ≤ t`, so the `t = 0` integrand dominates uniformly on the
  half-line and is integrable by `hfin`.
* `continuousOn_gevreyNormB_curve` is the assembly `I + II`, with `I` supplied by the hypothesis
  `hmod : EnerModulus P fcoeff q` — which *is* `I(t) → 0` — and the reverse triangle
  inequality supplied by the **sharp** (constant-`1`) Minkowski inequality
  `CylinderFourier.coeffNorm_add_le`. The crude `weightedCoeffSq_add_le` (constant `4`) would not
  do: any constant `> 1` leaves a non-zero limsup in the reverse-triangle step.

## What is hypothesised rather than derived

`Ener_ε`'s coefficient family `fcoeff` is an **abstract input** with no function space attached, so
nothing in this repository can prove that it varies continuously. What the three theorems below ask
for is therefore the modulus of continuity itself, `LandauDamping.EnerModulus`
(`BootstrapContinuity/Modulus.lean`) — the weakest hypothesis this proof can run from, and exactly
the content the superseded `X_*`-curve triple `(x, hxcont, hdiff)` was used to produce. What is owed
is a *proof of* `EnerModulus` from a solution of the regularized equation, not a function space:
register entry `DEC-P19-ener-modulus`, and it is why `MATH-bootstrap` stays open even though the
mathematics of `cor:P14-Ener-cont` is complete here. Two landed sufficient conditions discharge it
(`Gevrey/GlobalClosure/EnerModulus.lean`): `enerModulus_of_xast_curve` (the old `X_*` domination)
and `enerModulus_of_gevrey_continuity` (continuity in the fixed-radius Gevrey norm at `λ₁`).

## Interval and regime

Every statement is on the forward half-line `Set.Ici 0`: `t` is the physical time for the
pointwise statements and `T` the horizon for the running-sup statements. The half-line is
inherited from `EnerModulus` and from `Ener_eps`'s own window `Set.Icc 0 T`.

The three domination helpers (`bNormIntegrand_le_zero`, `weightedCoeffSq_B_ne_top_of_zero`,
`abs_gevreyNormB_sub_le`) ask for `0 ≤ t` even though today's `lam_le_lam_zero` holds at every
real `t`. That is deliberate: register entry `DEC-10` records that Slice B's tail-integral Gevrey
radius **grows** as `t` decreases, so `lam_le_lam_zero` must be gated at `0 ≤ t` when Slice B
lands. Confining the domination to the half-line — the only regime P14 uses — keeps this module
off that entry's consumer-audit list, at no cost to any statement here.

## Main theorems

* `bNormIntegrand`, `weightedCoeffSq_toReal_eq_integral`, `integrable_bNormIntegrand_zero` -- the
  Bochner form of `𝓜(W^B_t, a)` and the source's dominating function.
* `continuousOn_gevreyNormB_fixed` -- `lem:P14-pointwise-cont`, term `II`.
* `continuousOn_gevreyNormB_curve` -- `lem:P14-pointwise-cont`, the assembled statement.
* `continuousOn_enerFun`, `continuousOn_Ener_eps` -- `cor:P14-g-cont` and `cor:P14-Ener-cont`.
* `monotoneOn_Ener_eps` -- the nondecreasing clause of `def:P14-quantities`, energy side.
-/

namespace LandauDamping

open CylinderFourier MeasureTheory MultiIndex
open scoped ENNReal

variable {d : ℕ}

/-! ## The Bochner form of the `B`-surrogate functional -/

/-- **The `𝖡`-weighted integrand of `gevreyNormB`**, as a real-valued function on the coefficient
index space: `W^B_t(k,η)² · ‖a(k,η)‖²`.

Its `coeffMeasure`-integral is `(𝓜(W^B_t, a)).toReal` whenever `a` is a.e. strongly measurable
(`weightedCoeffSq_toReal_eq_integral`), which is what puts `gevreyNormB` in reach of the Bochner
dominated-convergence theorem.

Regime: every `P`, `t`, `a`, `p`; nonnegative unconditionally. -/
noncomputable def bNormIntegrand (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ)
    (p : CoeffIndex d d) : ℝ :=
  sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2 ^ 2 * ‖a p‖ ^ 2

/-- The `𝖡`-weighted integrand is nonnegative. Unconditional -- a product of squares. -/
theorem bNormIntegrand_nonneg (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ)
    (p : CoeffIndex d d) : 0 ≤ bNormIntegrand P t a p :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The `ℝ≥0∞` integrand of `weightedCoeffSq` at the `𝖡` weight **is** `ENNReal.ofReal` of the
real integrand `bNormIntegrand`. Both factors are nonnegative, so `ENNReal.ofReal` splits across
the product and the squares. -/
theorem ofReal_bNormIntegrand (P : LDParameters d) (t : ℝ) (a : CoeffIndex d d → ℂ)
    (p : CoeffIndex d d) :
    ENNReal.ofReal (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2) ^ 2
        * ‖a p‖ₑ ^ 2
      = ENNReal.ofReal (bNormIntegrand P t a p) := by
  rw [bNormIntegrand, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (sobolevGevreyWeight_nonneg (P.sigma + 1) (lam P t) P.s p.1 p.2),
    ← ENNReal.ofReal_mul (sq_nonneg _)]

/-- `bNormIntegrand P t a` is a.e. strongly measurable whenever `a` is: the weight is measurable
in the velocity frequency for each lattice mode (`measurable_sobolevGevreyWeight`) and the
lattice leg is countable. -/
theorem aestronglyMeasurable_bNormIntegrand (P : LDParameters d) (t : ℝ)
    {a : CoeffIndex d d → ℂ} (hmeas : AEStronglyMeasurable a (coeffMeasure d d)) :
    AEStronglyMeasurable (bNormIntegrand P t a) (coeffMeasure d d) := by
  have hW : AEStronglyMeasurable
      (fun p : CoeffIndex d d => sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2)
      (coeffMeasure d d) :=
    (measurable_weight_uncurry
      (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)).aestronglyMeasurable
  exact (hW.pow 2).mul ((hmeas.norm).pow 2)

/-- **The Bochner form of the `𝖡`-surrogate functional.** For an a.e. strongly measurable
coefficient field,

    (𝓜(W^B_t, a)).toReal = ∫ p, W^B_t(p)² ‖a(p)‖² d(coeffMeasure d d) .

Unconditional in the finiteness of `𝓜`: at the junk value `⊤` both sides are `0`, since
`(⊤ : ℝ≥0∞).toReal = 0` and the Bochner integral of a non-integrable function is `0` as well.

Regime: every `P`, `t`, and every a.e. strongly measurable `a`. -/
theorem weightedCoeffSq_toReal_eq_integral (P : LDParameters d) (t : ℝ)
    {a : CoeffIndex d d → ℂ} (hmeas : AEStronglyMeasurable a (coeffMeasure d d)) :
    (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a).toReal
      = ∫ p, bNormIntegrand P t a p ∂(coeffMeasure d d) := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p => bNormIntegrand_nonneg P t a p)
      (aestronglyMeasurable_bNormIntegrand P t hmeas),
    weightedCoeffSq_eq_lintegral (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      hmeas]
  exact congrArg ENNReal.toReal
    (lintegral_congr fun p => ofReal_bNormIntegrand P t a p)

/-- **The source's dominating function is integrable.** `bNormIntegrand P 0 a` -- the `t = 0`
integrand -- is `coeffMeasure`-integrable exactly when `𝓜(W^B_0, a) ≠ ⊤`, which is `hfin`.

Regime: every `P` and every a.e. strongly measurable `a` with finite `t = 0` functional. -/
theorem integrable_bNormIntegrand_zero (P : LDParameters d) {a : CoeffIndex d d → ℂ}
    (hmeas : AEStronglyMeasurable a (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) a ≠ ⊤) :
    Integrable (bNormIntegrand P 0 a) (coeffMeasure d d) := by
  refine ⟨aestronglyMeasurable_bNormIntegrand P 0 hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
    bNormIntegrand_nonneg P 0 a p)]
  have hrw : (∫⁻ p, ENNReal.ofReal (bNormIntegrand P 0 a p) ∂(coeffMeasure d d))
      = weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) a := by
    rw [weightedCoeffSq_eq_lintegral (measurable_sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s)
      hmeas]
    exact lintegral_congr fun p => (ofReal_bNormIntegrand P 0 a p).symm
  rw [hrw]
  exact lt_top_iff_ne_top.mpr hfin

/-- **The domination step of `lem:P14-pointwise-cont`.** For `0 ≤ t` the Gevrey radius satisfies
`λ(t) ≤ λ(0)` (`lam_le_lam_zero`) and the Gevrey weight increases with its radius, so the
integrand at time `t` never exceeds the integrand at time `0`.

This is the source's `𝖡(t,k,η) ≤ 𝖡(0,k,η)` -- stated here directly on the squared integrand, so
no factor `2` or `4` appears: the source's `4` came from expanding a *difference* of symbols,
which the Bochner dominated-convergence theorem does not require.

Interval/regime: `0 ≤ t`, and the restriction is deliberate. Today's `lam_le_lam_zero` holds at
every real `t`, but register entry `DEC-10` records that Slice B's tail-integral radius grows as
`t` decreases, so the unrestricted form must be gated at `0 ≤ t` when that lands. Asking for the
half-line here -- which is the only regime P14 uses -- keeps this module off that entry's
consumer-audit list. -/
theorem bNormIntegrand_le_zero (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t)
    (a : CoeffIndex d d → ℂ) (p : CoeffIndex d d) :
    bNormIntegrand P t a p ≤ bNormIntegrand P 0 a p := by
  have _ : 0 ≤ t := ht
  have hle : sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2
      ≤ sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s p.1 p.2 :=
    sobolevGevreyWeight_mono_lam (lam_le_lam_zero P ht) (P.sigma + 1) P.s p.1 p.2
  have hnn : 0 ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2 :=
    sobolevGevreyWeight_nonneg (P.sigma + 1) (lam P t) P.s p.1 p.2
  unfold bNormIntegrand
  gcongr

/-- Pointwise in `(k, η)`, the `𝖡`-weighted integrand is continuous in time: the only
time-dependence is the Gevrey radius `λ(t)` inside the exponential, and `λ` is continuous
(`continuous_lam`). -/
theorem continuous_bNormIntegrand_time (P : LDParameters d) (a : CoeffIndex d d → ℂ)
    (p : CoeffIndex d d) : Continuous fun t : ℝ => bNormIntegrand P t a p := by
  have hw : Continuous fun t : ℝ =>
      sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s p.1 p.2 := by
    simp only [sobolevGevreyWeight]
    exact continuous_const.mul
      (Real.continuous_exp.comp ((continuous_lam P).mul continuous_const))
  exact (hw.pow 2).mul continuous_const

/-! ## `lem:P14-pointwise-cont`, term `II`: the coefficient field held fixed -/

/-- **`lem:P14-pointwise-cont`, term `II`.** For a **fixed** coefficient field `a`, the
`𝖡`-surrogate norm `t ↦ ‖𝖡(t,∇) a‖` is continuous on `[0, ∞)`.

`hmeas` and `hfin` are added hypotheses; `hfin` is unavoidable, since `toReal ⊤ = 0` makes the
statement vacuous without it, and it is the guard `InitialBounds.SmallData.finite` and
`CarrierDomination.norm_sq_le_gevreyNormB_sq` already carry.

Interval/regime: the forward half-line `Set.Ici 0`, and the argument is confined to it -- the
domination `bNormIntegrand P t a ≤ bNormIntegrand P 0 a` is asked for only at `0 ≤ t`, so the
proof survives `DEC-10` Slice B's gating of `lam_le_lam_zero`. The route is Mathlib's
`MeasureTheory.continuousWithinAt_of_dominated` on `coeffMeasure d d`, applied at each
`t₀ ∈ Set.Ici 0`, followed by `Real.continuous_sqrt`. -/
theorem continuousOn_gevreyNormB_fixed (P : LDParameters d) (a : CoeffIndex d d → ℂ)
    (hmeas : AEStronglyMeasurable a (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) a ≠ ⊤) :
    ContinuousOn (fun t => gevreyNormB P t a) (Set.Ici 0) := by
  have hint : ContinuousOn
      (fun t : ℝ => ∫ p, bNormIntegrand P t a p ∂(coeffMeasure d d)) (Set.Ici 0) := by
    intro t₀ ht₀
    refine continuousWithinAt_of_dominated
      (Filter.Eventually.of_forall fun t => aestronglyMeasurable_bNormIntegrand P t hmeas)
      ?_ (integrable_bNormIntegrand_zero P hmeas hfin)
      (Filter.Eventually.of_forall fun p =>
        (continuous_bNormIntegrand_time P a p).continuousWithinAt)
    refine Filter.eventually_iff_exists_mem.mpr ⟨Set.Ici 0, self_mem_nhdsWithin, ?_⟩
    intro t ht
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_of_nonneg (bNormIntegrand_nonneg P t a p)]
    exact bNormIntegrand_le_zero P ht a p
  have hEq : (fun t : ℝ => gevreyNormB P t a)
      = fun t : ℝ => Real.sqrt (∫ p, bNormIntegrand P t a p ∂(coeffMeasure d d)) := by
    funext t
    rw [gevreyNormB_def, weightedCoeffSq_toReal_eq_integral P t hmeas]
  rw [hEq]
  exact Real.continuous_sqrt.comp_continuousOn hint

/-! ## `lem:P14-pointwise-cont`, the assembled statement -/

/-- **Finiteness transfers from `t = 0` to every time.** Since `λ(t) ≤ λ(0)` the `𝖡` weight at
time `t` is pointwise below the one at time `0`, so `𝓜(W^B_0, a) ≠ ⊤` forces `𝓜(W^B_t, a) ≠ ⊤`.

This is what lets `continuousOn_gevreyNormB_curve` carry a single `t = 0` finiteness hypothesis
instead of one per time. Interval/regime: `0 ≤ t`, asked for on the same `DEC-10` grounds as
`bNormIntegrand_le_zero`. -/
theorem weightedCoeffSq_B_ne_top_of_zero (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t)
    {a : CoeffIndex d d → ℂ}
    (hfin : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) a ≠ ⊤) :
    weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a ≠ ⊤ := by
  have _ : 0 ≤ t := ht
  exact ne_top_of_le_ne_top hfin
    (weightedCoeffSq_mono_weight
      (fun k η => sobolevGevreyWeight_mono_lam (lam_le_lam_zero P ht) (P.sigma + 1) P.s k η) a)

/-- **The reverse triangle inequality for `gevreyNormB` in its coefficient argument.**

`|‖𝖡(t,∇) a‖ − ‖𝖡(t,∇) b‖| ≤ ‖𝖡(t,∇)(a − b)‖`, at a single fixed time `t`.

The constant is `1`, which is the whole point: it comes from the **sharp** coefficient-field
Minkowski inequality `CylinderFourier.coeffNorm_add_le`, not from the crude
`weightedCoeffSq_add_le` whose constant is `4`. Any constant `> 1` would leave a non-zero limsup
in the assembly below.

Interval/regime: one fixed time `0 ≤ t`; both fields a.e. strongly measurable with finite `t = 0`
functional (finiteness at `t` itself follows, by `weightedCoeffSq_B_ne_top_of_zero`, which is
where the sign hypothesis is used). -/
theorem abs_gevreyNormB_sub_le (P : LDParameters d) {t : ℝ} (ht : 0 ≤ t)
    {a b : CoeffIndex d d → ℂ}
    (hma : AEStronglyMeasurable a (coeffMeasure d d))
    (hmb : AEStronglyMeasurable b (coeffMeasure d d))
    (hfa : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) a ≠ ⊤)
    (hfb : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) b ≠ ⊤) :
    |gevreyNormB P t a - gevreyNormB P t b| ≤ gevreyNormB P t (a - b) := by
  have hW : ∀ k : Fin d → ℤ, Measurable
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k :
        EuclideanSpace ℝ (Fin d) → ℝ) :=
    fun k => measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k
  have hWnn : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      0 ≤ sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k η :=
    fun k η => sobolevGevreyWeight_nonneg (P.sigma + 1) (lam P t) P.s k η
  have hat : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) a ≠ ⊤ :=
    weightedCoeffSq_B_ne_top_of_zero P ht hfa
  have hbt : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) b ≠ ⊤ :=
    weightedCoeffSq_B_ne_top_of_zero P ht hfb
  have hdt : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (a - b) ≠ ⊤ :=
    weightedCoeffSq_sub_ne_top hW hma hmb hat hbt
  have hmd : AEStronglyMeasurable (a - b) (coeffMeasure d d) := hma.sub hmb
  -- `a = (a - b) + b`, so the sharp Minkowski inequality bounds `‖a‖` by `‖a-b‖ + ‖b‖`.
  have h₁ : gevreyNormB P t a ≤ gevreyNormB P t (a - b) + gevreyNormB P t b := by
    have := coeffNorm_add_le hW hWnn hmd hmb hdt hbt
    rwa [sub_add_cancel] at this
  -- and symmetrically `b = (b - a) + a`, with `‖b-a‖ = ‖a-b‖` by `weightedCoeffSq_neg`.
  have hneg : Real.sqrt
        (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (b - a)).toReal
      = Real.sqrt
        (weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (a - b)).toReal := by
    rw [← neg_sub a b, weightedCoeffSq_neg]
  have h₂ : gevreyNormB P t b ≤ gevreyNormB P t (a - b) + gevreyNormB P t a := by
    have hdt' : weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s) (b - a) ≠ ⊤ :=
      weightedCoeffSq_sub_ne_top hW hmb hma hbt hat
    have h := coeffNorm_add_le hW hWnn (hmb.sub hma) hma hdt' hat
    rw [sub_add_cancel, hneg] at h
    exact h
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **`lem:P14-pointwise-cont`**, assembled: for a coefficient family `fcoeff` with a modulus of
continuity in the `𝖡`-surrogate norm, the summand `t ↦ ‖𝖡(t,∇)(v^α f_ε(t))‖` is continuous on
`[0, ∞)`.

The source's split `|g_α(t) − g_α(t₀)| ≤ I(t) + II(t)` is realised as: `II` is
`continuousOn_gevreyNormB_fixed` at the frozen field `fcoeff t₀ α`, and `I` is
`abs_gevreyNormB_sub_le` (the reverse triangle inequality, constant `1`) followed by `hmod`, which
says exactly that `I(t) → 0`.

`hmod : EnerModulus P fcoeff q` -- that the abstract `fcoeff` has a modulus of continuity -- is an
added hypothesis, because `Ener_ε`'s coefficient family is an abstract input with no function space
fixed. It is `I(t) → 0` verbatim, which is the weakest hypothesis this proof can be run from and
therefore the easiest for a later packet to discharge from an actual solution. It **supersedes** the
landed `X_*`-curve triple `(x, hxcont, hdiff)`, which is strictly stronger and is retained as the
sufficient condition `enerModulus_of_xast_curve`; `enerModulus_of_gevrey_continuity` is the
fixed-radius Gevrey-norm route. `hmeas` and `hfin` are the added hypotheses of
`continuousOn_gevreyNormB_fixed`, quantified over the times and the multi-indices at which they
are used.

Interval/regime: the forward half-line `Set.Ici 0`, and every hypothesis is asked for only there.
No constant appears: the reverse triangle inequality is sharp. -/
theorem continuousOn_gevreyNormB_curve (P : LDParameters d) {q : ℕ}
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hmod : EnerModulus P fcoeff q)
    (hmeas : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      AEStronglyMeasurable (fcoeff t α) (coeffMeasure d d))
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d q,
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) (fcoeff t α) ≠ ⊤)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d q) :
    ContinuousOn (fun t => gevreyNormB P t (fcoeff t α)) (Set.Ici 0) := by
  intro t₀ ht₀
  -- `II`: the field is frozen at `t₀` and only the symbol moves.
  have hG : ContinuousWithinAt (fun t => gevreyNormB P t (fcoeff t₀ α)) (Set.Ici 0) t₀ :=
    continuousOn_gevreyNormB_fixed P (fcoeff t₀ α) (hmeas t₀ ht₀ α hα) (hfin t₀ ht₀ α hα) t₀ ht₀
  -- `I`: the reverse triangle inequality, then the modulus of continuity itself.
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ),
      ‖gevreyNormB P t (fcoeff t α) - gevreyNormB P t (fcoeff t₀ α)‖
        ≤ gevreyNormB P t (fcoeff t α - fcoeff t₀ α) := by
    intro t ht
    rw [Real.norm_eq_abs]
    exact abs_gevreyNormB_sub_le P ht (hmeas t ht α hα) (hmeas t₀ ht₀ α hα)
      (hfin t ht α hα) (hfin t₀ ht₀ α hα)
  have hzero : Filter.Tendsto
      (fun t => gevreyNormB P t (fcoeff t α) - gevreyNormB P t (fcoeff t₀ α))
      (nhdsWithin t₀ (Set.Ici (0 : ℝ))) (nhds 0) :=
    squeeze_zero_norm' (Filter.eventually_iff_exists_mem.mpr
      ⟨Set.Ici (0 : ℝ), self_mem_nhdsWithin, hbound⟩) (hmod t₀ ht₀ α hα)
  have hsum := hzero.add hG
  simpa [ContinuousWithinAt] using hsum

/-! ## `cor:P14-g-cont` and `cor:P14-Ener-cont` -/

/-- **`cor:P14-g-cont`**: the velocity-moment sum `𝖤(t) = ∑_{|α| ≤ ⌊m⌋₊} ‖𝖡(t,∇)(v^α f_ε(t))‖`
is continuous on `[0, ∞)` -- a finite sum of the summands of `continuousOn_gevreyNormB_curve`,
taken at `q = ⌊P.m⌋₊`.

Interval/regime: the forward half-line `Set.Ici 0`, hypotheses as in
`continuousOn_gevreyNormB_curve`. -/
theorem continuousOn_enerFun (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hmod : EnerModulus P fcoeff (Nat.floor P.m))
    (hmeas : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (fcoeff t α) (coeffMeasure d d))
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) (fcoeff t α) ≠ ⊤) :
    ContinuousOn (EnergyBootstrap.enerFun P fcoeff) (Set.Ici 0) :=
  continuousOn_finsetSum _ fun _ hα =>
    continuousOn_gevreyNormB_curve P fcoeff hmod hmeas hfin hα

/-- **`cor:P14-Ener-cont`**: `T ↦ Ener_ε(T)` is continuous on `[0, ∞)`.

`Ener_eps P fcoeff` **is** `RunningSup.runningSup (EnergyBootstrap.enerFun P fcoeff)`
definitionally (`Ener_eps_eq_sSup_enerFun` is `rfl`), so this is `cor:P14-g-cont` fed to
`RunningSup.continuousOn_runningSup`, which is `lem:P14-running-sup`.

Interval/regime: the horizon runs over the forward half-line `Set.Ici 0`; hypotheses as in
`continuousOn_enerFun`, i.e. inherited from `hmod`. -/
theorem continuousOn_Ener_eps (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hmod : EnerModulus P fcoeff (Nat.floor P.m))
    (hmeas : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (fcoeff t α) (coeffMeasure d d))
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) (fcoeff t α) ≠ ⊤) :
    ContinuousOn (Ener_eps P fcoeff) (Set.Ici 0) :=
  RunningSup.continuousOn_runningSup
    (continuousOn_enerFun P fcoeff hmod hmeas hfin)

/-- **`def:P14-quantities`, the nondecreasing clause for `Ener_ε`**: `T ↦ Ener_ε(T)` is monotone
on `[0, ∞)`.

Monotonicity of a running supremum is nesting of the windows; the only reason the hypotheses of
`continuousOn_enerFun` appear here at all is the `BddAbove` side condition that
`RunningSup.bddAbove_image_Icc` derives from continuity of the summand.

Interval/regime: the forward half-line `Set.Ici 0`. -/
theorem monotoneOn_Ener_eps (P : LDParameters d)
    (fcoeff : ℝ → (Fin d → ℕ) → CoeffIndex d d → ℂ)
    (hmod : EnerModulus P fcoeff (Nat.floor P.m))
    (hmeas : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (fcoeff t α) (coeffMeasure d d))
    (hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevGevreyWeight (P.sigma + 1) (lam P 0) P.s) (fcoeff t α) ≠ ⊤) :
    MonotoneOn (Ener_eps P fcoeff) (Set.Ici 0) :=
  RunningSup.monotoneOn_runningSup
    (continuousOn_enerFun P fcoeff hmod hmeas hfin)

end LandauDamping
