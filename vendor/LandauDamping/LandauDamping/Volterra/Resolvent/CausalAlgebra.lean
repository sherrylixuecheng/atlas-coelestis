import Mathlib
import AnalysisBase.HarmonicAnalysis.ConvolutionLp

/-!
# Causal convolution on a bounded interval: the `L¹((0,T))` algebra (P10 Layer A)

`def:P10-conv` and `lem:P10-conv-alg`. This file is about scalar functions of one real variable —
no frequency, no multiplier, no PDE.

    causalConv a c t = ∫_{(0,t]} a(t − τ)·c(τ) dτ

and the three parts of `lem:P10-conv-alg`: the `L¹` bound `‖a∗c‖₁ ≤ ‖a‖₁‖c‖₁` together with
integrability of the output, commutativity, and associativity — all on the bounded interval
`(0,T)` that P10 works over.

## The one bookkeeping device: truncation

Everything reduces to the **full line** by zero-extension outside `(0,T)`:
`trunc T a = (Set.Ioo 0 T).indicator a`. Two facts make the reduction exact rather than
approximate, and they are the content of `causalConv_trunc` and the two nested variants:

* for `t ∈ (0,T)` the causal integral `∫_{(0,t]}` only ever evaluates `a` at `t − τ ∈ [0,t)` and `c`
  at `τ ∈ (0,t]`, and `[0,t) ∪ (0,t] ⊆ [0,T)`, so replacing `a, c` by their truncations changes
  nothing except at the single point `τ = t` — a null set, which is why the reductions are stated
  after `integral_Ioc_eq_integral_Ioo` moves the domain to the **open** `(0,t)`;
* `causalConv a c t = 0` for `t ≤ 0` unconditionally (`Set.Ioc 0 t = ∅`), so a truncated pair's
  causal convolution is itself supported in `[0,∞)` and the reduction iterates.

The `Ioo`/`Ioc` seam is therefore crossed **once**, here, and no later file in this subtree sees it
(the blueprint's risk 2).

## Two different engines, deliberately

* **`(i)` and the slice integrability go through `AnalysisBase`'s
  `Volterra.young_convolution_Lp`** at `p = 1`. Its integrand is `t ↦ ∫ s, f s · g (t − s)`, which
  is `causalConv g f` after `mul_comm`, so no new abstract lemma is needed — the base's Young layer
  is already load-bearing (`_formalization/deferrals.yaml#PROM-young`).
* **`(iii)` goes through Mathlib's `MeasureTheory.convolution_assoc`.** Its three
  `ConvolutionExistsAt` side conditions are supplied by `Integrable.ae_convolution_exists` and
  `Integrable.integrable_convolution` on the truncations, so the conclusion is a.e. in the
  evaluation point — which is all `lem:P10-conv-alg`(iii) claims.

`(ii)` needs neither: `intervalIntegral.integral_comp_sub_left` is the substitution `u = t − τ` and
holds with **no** integrability hypothesis, so `causalConv_comm` is proved pointwise at every `t`,
which is stronger than the source's a.e. claim.

## Placement

Written in this repository rather than in `AnalysisBase` because it is a *bridge over Mathlib* for
one packet, not a reusable analysis layer, and because the blueprint's §Placement asks to see
whether `lem:P10-resolvent-solve` really needs it before a wrapper is promoted. It does (see
`Solve.lean`), so the promotion question is now live and is filed as
`_formalization/deferrals.yaml#PROM-P10-causalconv`.
-/

open MeasureTheory

namespace Volterra.Resolvent

/-! ## The causal convolution and its two structural facts -/

/-- **`def:P10-conv` / `eq:P10-conv`.** The causal convolution on `[0,T]`,
`(a ∗ c)(t) = ∫₀^t a(t−τ)c(τ) dτ`, spelled over `Set.Ioc 0 t` to match
`Volterra.volterraOp` and `AnalysisBase`'s `volterra_absorption_Lp`.

Regime: defined at every real `t`; for `t ≤ 0` the domain is empty and the value is `0`
(`causalConv_eq_zero_of_nonpos`). The forward-time interpretation is imposed by the consumers. -/
noncomputable def causalConv (a c : ℝ → ℂ) : ℝ → ℂ :=
  fun t => ∫ τ in Set.Ioc (0 : ℝ) t, a (t - τ) * c τ

theorem causalConv_def (a c : ℝ → ℂ) (t : ℝ) :
    causalConv a c t = ∫ τ in Set.Ioc (0 : ℝ) t, a (t - τ) * c τ := rfl

/-- `(a ∗ c)(t) = 0` for `t ≤ 0`: the integration domain `Set.Ioc 0 t` is empty. Unconditional —
no integrability, no support hypothesis. This is what lets the truncation reduction iterate through
nested convolutions. -/
theorem causalConv_eq_zero_of_nonpos (a c : ℝ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    causalConv a c t = 0 := by
  rw [causalConv_def, Set.Ioc_eq_empty (by simpa using ht)]
  simp

/-- **`lem:P10-conv-alg`(ii), pointwise.** `a ∗ c = c ∗ a` at **every** real `t`.

Stronger than the source's "a.e. on `(0,T)`", and it needs no integrability: the substitution
`u = t − τ` is `intervalIntegral.integral_comp_sub_left`, which is an identity of measure-preserving
reparametrisation and therefore holds for the junk value too. -/
theorem causalConv_comm (a c : ℝ → ℂ) (t : ℝ) : causalConv a c t = causalConv c a t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [causalConv_eq_zero_of_nonpos a c ht, causalConv_eq_zero_of_nonpos c a ht]
  · have h0t : (0 : ℝ) ≤ t := ht.le
    rw [causalConv_def, causalConv_def, ← intervalIntegral.integral_of_le h0t,
      ← intervalIntegral.integral_of_le h0t]
    calc (∫ τ in (0 : ℝ)..t, a (t - τ) * c τ)
        = ∫ x in (0 : ℝ)..t, a x * c (t - x) := by
          have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
            (fun u => a u * c (t - u)) t
          simpa [sub_sub_cancel] using h
      _ = ∫ τ in (0 : ℝ)..t, c (t - τ) * a τ :=
          intervalIntegral.integral_congr fun x _ => by ring

/-! ## Truncation: the single crossing of the `Ioo`/`Ioc`, bounded/full-line seams -/

/-- Zero-extension of `a` outside the open interval `(0,T)`. -/
noncomputable def trunc (T : ℝ) (a : ℝ → ℂ) : ℝ → ℂ := Set.indicator (Set.Ioo 0 T) a

theorem trunc_apply {T t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (a : ℝ → ℂ) :
    trunc T a t = a t := Set.indicator_of_mem ht a

theorem trunc_nonpos {T t : ℝ} (ht : t ≤ 0) (a : ℝ → ℂ) : trunc T a t = 0 :=
  Set.indicator_of_notMem (fun h : t ∈ Set.Ioo (0 : ℝ) T => absurd h.1 (not_lt.mpr ht)) a

/-- `trunc T a` is globally integrable exactly when `a` is integrable on `(0,T)`. -/
theorem integrable_trunc {T : ℝ} {a : ℝ → ℂ} (ha : IntegrableOn a (Set.Ioo 0 T)) :
    Integrable (trunc T a) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr ha

theorem memLp_one_trunc {T : ℝ} {a : ℝ → ℂ} (ha : IntegrableOn a (Set.Ioo 0 T)) :
    MemLp (trunc T a) 1 volume :=
  memLp_one_iff_integrable.mpr (integrable_trunc ha)

/-- `∫ ‖trunc T a‖ = ∫_{(0,T)} ‖a‖`: the zero-extension is an `L¹` isometry. -/
theorem integral_norm_trunc {T : ℝ} (a : ℝ → ℂ) :
    (∫ t : ℝ, ‖trunc T a t‖) = ∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖ := by
  have hnorm : (fun t : ℝ => ‖trunc T a t‖)
      = Set.indicator (Set.Ioo 0 T) (fun t => ‖a t‖) := by
    funext t
    rw [trunc, norm_indicator_eq_indicator_norm]
  rw [hnorm, integral_indicator measurableSet_Ioo]

/-! ## Reduction to the full line -/

/-- For a pair vanishing on `(-∞,0]` the causal integral **is** the full-line integral: the
integrand `a(t−τ)c(τ)` is supported in `τ ∈ (0,t)`, because `c` kills `τ ≤ 0` and `a` kills
`τ ≥ t`. -/
theorem integral_eq_causalConv {a c : ℝ → ℂ} (ha0 : ∀ r : ℝ, r ≤ 0 → a r = 0)
    (hc0 : ∀ r : ℝ, r ≤ 0 → c r = 0) (t : ℝ) :
    (∫ τ : ℝ, a (t - τ) * c τ) = causalConv a c t := by
  have key : ∀ τ : ℝ, a (t - τ) * c τ
      = Set.indicator (Set.Ioo 0 t) (fun τ => a (t - τ) * c τ) τ := by
    intro τ
    by_cases hτ : τ ∈ Set.Ioo (0 : ℝ) t
    · rw [Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem hτ]
      rcases le_or_gt τ 0 with h | h
      · rw [hc0 τ h, mul_zero]
      · have hle : t ≤ τ := by
          rcases le_or_gt t τ with h' | h'
          · exact h'
          · exact absurd (Set.mem_Ioo.mpr ⟨h, h'⟩) hτ
        rw [ha0 (t - τ) (by linarith), zero_mul]
  calc (∫ τ : ℝ, a (t - τ) * c τ)
      = ∫ τ : ℝ, Set.indicator (Set.Ioo 0 t) (fun τ => a (t - τ) * c τ) τ :=
        integral_congr_ae (Filter.Eventually.of_forall key)
    _ = ∫ τ in Set.Ioo (0 : ℝ) t, a (t - τ) * c τ := integral_indicator measurableSet_Ioo
    _ = causalConv a c t := by
        rw [causalConv_def, integral_Ioc_eq_integral_Ioo]

/-- The causal convolution of a pair vanishing on `(-∞,0]` is Mathlib's full-line convolution
against `ContinuousLinearMap.mul ℂ ℂ`. This is the gateway to `MeasureTheory.convolution_assoc`. -/
theorem causalConv_eq_convolution {a c : ℝ → ℂ} (ha0 : ∀ r : ℝ, r ≤ 0 → a r = 0)
    (hc0 : ∀ r : ℝ, r ≤ 0 → c r = 0) (t : ℝ) :
    causalConv a c t = convolution a c (ContinuousLinearMap.mul ℂ ℂ) volume t := by
  rw [convolution_mul_swap]
  exact (integral_eq_causalConv ha0 hc0 t).symm

/-- The causal convolution of a pair vanishing on `(-∞,0]` in the `young_convolution_Lp` spelling
`t ↦ ∫ s, c(s)·a(t−s)`, obtained from `integral_eq_causalConv` by `mul_comm`. -/
theorem causalConv_eq_integral_mul {a c : ℝ → ℂ} (ha0 : ∀ r : ℝ, r ≤ 0 → a r = 0)
    (hc0 : ∀ r : ℝ, r ≤ 0 → c r = 0) (t : ℝ) :
    causalConv a c t = ∫ s : ℝ, c s * a (t - s) := by
  rw [← integral_eq_causalConv ha0 hc0 t]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)

/-! ## Truncation does not change the causal convolution inside `(0,T)` -/

/-- For `t ∈ (0,T)`, `(a ∗ c)(t)` depends only on `a, c` restricted to `(0,T)`. -/
theorem causalConv_trunc {T t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (a c : ℝ → ℂ) :
    causalConv a c t = causalConv (trunc T a) (trunc T c) t := by
  rw [causalConv_def, causalConv_def, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
  obtain ⟨hτ0, hτt⟩ := hτ
  rw [trunc_apply (Set.mem_Ioo.mpr ⟨by linarith, by linarith [ht.2]⟩) a,
    trunc_apply (Set.mem_Ioo.mpr ⟨hτ0, by linarith [ht.2]⟩) c]

/-- The outer-nesting version of `causalConv_trunc`. -/
theorem causalConv_causalConv_trunc {T t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (a c e : ℝ → ℂ) :
    causalConv (causalConv a c) e t
      = causalConv (causalConv (trunc T a) (trunc T c)) (trunc T e) t := by
  rw [causalConv_def, causalConv_def, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
  obtain ⟨hτ0, hτt⟩ := hτ
  rw [trunc_apply (T := T) (Set.mem_Ioo.mpr ⟨hτ0, by linarith [ht.2]⟩) e,
    causalConv_trunc (T := T) (Set.mem_Ioo.mpr ⟨by linarith, by linarith [ht.2]⟩) a c]

/-- The inner-nesting version of `causalConv_trunc`. -/
theorem causalConv_trunc_causalConv {T t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (a c e : ℝ → ℂ) :
    causalConv a (causalConv c e) t
      = causalConv (trunc T a) (causalConv (trunc T c) (trunc T e)) t := by
  rw [causalConv_def, causalConv_def, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
  obtain ⟨hτ0, hτt⟩ := hτ
  rw [trunc_apply (T := T) (Set.mem_Ioo.mpr ⟨by linarith, by linarith [ht.2]⟩) a,
    causalConv_trunc (T := T) (Set.mem_Ioo.mpr ⟨hτ0, by linarith [ht.2]⟩) c e]

/-! ## `lem:P10-conv-alg`(i) — the `L¹` algebra -/

/-- The pointwise identification of `causalConv a c` on `(0,T)` with the full-line Young integrand
of the truncations, used by every `(i)`-type statement below. -/
theorem causalConv_eq_young_integrand {T t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) (a c : ℝ → ℂ) :
    causalConv a c t = ∫ s : ℝ, trunc T c s * trunc T a (t - s) := by
  rw [causalConv_trunc ht a c]
  exact causalConv_eq_integral_mul (fun r hr => trunc_nonpos hr a)
    (fun r hr => trunc_nonpos hr c) t

/-- **`lem:P10-conv-alg`(i), the membership half.** For `a, c ∈ L¹((0,T))` the causal convolution
is defined a.e. on `(0,T)` and lies in `L¹((0,T))`.

Route: `young_convolution_Lp` at `p = 1` applied to the truncations `trunc T c`, `trunc T a` (in
that order — the base's integrand is `∫ s, f s · g (t−s)`), then transported to `(0,T)` by
`causalConv_eq_young_integrand`. -/
theorem causalConv_integrableOn {T : ℝ} {a c : ℝ → ℂ}
    (ha : IntegrableOn a (Set.Ioo 0 T)) (hc : IntegrableOn c (Set.Ioo 0 T)) :
    IntegrableOn (causalConv a c) (Set.Ioo 0 T) := by
  obtain ⟨-, hmem, -⟩ :=
    Volterra.young_convolution_Lp (p := 1) le_rfl (memLp_one_trunc hc) (memLp_one_trunc ha)
  refine ((memLp_one_iff_integrable.mp hmem).integrableOn).congr_fun ?_ measurableSet_Ioo
  exact fun t ht => (causalConv_eq_young_integrand ht a c).symm

/-- **`lem:P10-conv-alg`(i), the bound half.**
`∫_{(0,T)} ‖(a∗c)(t)‖ dt ≤ (∫_{(0,T)} ‖a‖)·(∫_{(0,T)} ‖c‖)`.

Route: `young_convolution_Lp` at `p = 1` gives the `eLpNorm` inequality on the full line for the
truncations; `integral_norm_trunc` turns each factor into the `(0,T)` integral, and
`ENNReal.ofReal_le_ofReal_iff` descends the inequality to `ℝ`. The step from `(0,T)` to the full
line on the left is monotonicity of a nonnegative integral (`setIntegral_le_integral`), which is
where the truncation being *supported* in `(0,T)` is not needed — the left side only gets larger. -/
theorem integral_norm_causalConv_le {T : ℝ} {a c : ℝ → ℂ}
    (ha : IntegrableOn a (Set.Ioo 0 T)) (hc : IntegrableOn c (Set.Ioo 0 T)) :
    (∫ t in Set.Ioo (0 : ℝ) T, ‖causalConv a c t‖)
      ≤ (∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖) * ∫ t in Set.Ioo (0 : ℝ) T, ‖c t‖ := by
  obtain ⟨-, hmem, hbd⟩ :=
    Volterra.young_convolution_Lp (p := 1) le_rfl (memLp_one_trunc hc) (memLp_one_trunc ha)
  set F : ℝ → ℂ := fun t => ∫ s : ℝ, trunc T c s * trunc T a (t - s) with hF
  have hFint : Integrable F volume := memLp_one_iff_integrable.mp hmem
  -- the three `eLpNorm`s as real integrals
  have hone : ∀ f : ℝ → ℂ, Integrable f volume →
      eLpNorm f 1 volume = ENNReal.ofReal (∫ t : ℝ, ‖f t‖) := by
    intro f hf
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf]
  rw [hone F hFint, hone _ (integrable_trunc hc), hone _ (integrable_trunc ha),
    ← ENNReal.ofReal_mul (by positivity), integral_norm_trunc, integral_norm_trunc] at hbd
  have hprod : (0 : ℝ) ≤ (∫ t in Set.Ioo (0 : ℝ) T, ‖c t‖) * ∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖ := by
    have h1 : (0 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖ :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
    have h2 : (0 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) T, ‖c t‖ :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _
    positivity
  have hreal : (∫ t : ℝ, ‖F t‖)
      ≤ (∫ t in Set.Ioo (0 : ℝ) T, ‖c t‖) * ∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖ :=
    (ENNReal.ofReal_le_ofReal_iff hprod).mp hbd
  calc (∫ t in Set.Ioo (0 : ℝ) T, ‖causalConv a c t‖)
      = ∫ t in Set.Ioo (0 : ℝ) T, ‖F t‖ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [causalConv_eq_young_integrand ht a c]
    _ ≤ ∫ t : ℝ, ‖F t‖ :=
        setIntegral_le_integral hFint.norm
          (Filter.Eventually.of_forall fun t => norm_nonneg _)
    _ ≤ (∫ t in Set.Ioo (0 : ℝ) T, ‖c t‖) * ∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖ := hreal
    _ = (∫ t in Set.Ioo (0 : ℝ) T, ‖a t‖) * ∫ t in Set.Ioo (0 : ℝ) T, ‖c t‖ := mul_comm _ _

/-- **The a.e. slice integrability that `lem:P10-resolvent-solve` and
`thm:P10-resolvent-bound`(i) both consume.** For `a, c ∈ L¹((0,T))` and a.e. `t ∈ (0,T)`, the
integrand of `(a∗c)(t)` is genuinely integrable on `(0,t]` — i.e. the causal integral converges
absolutely rather than returning a junk value.

Route: `young_convolution_Lp`'s first conclusion at `p = 1`, transported to the bounded interval.
The domain is moved from `Ioc 0 t` to `Ioo 0 t` (`Ioc_ae_eq_Ioo`) before the truncations are
substituted, because at the endpoint `τ = t` the truncation `trunc T a 0 = 0` differs from
`a 0`. -/
theorem ae_integrableOn_causalConv_slice {T : ℝ} {a c : ℝ → ℂ}
    (ha : IntegrableOn a (Set.Ioo 0 T)) (hc : IntegrableOn c (Set.Ioo 0 T)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      IntegrableOn (fun τ => a (t - τ) * c τ) (Set.Ioc 0 t) := by
  obtain ⟨hslice, -, -⟩ :=
    Volterra.young_convolution_Lp (p := 1) le_rfl (memLp_one_trunc hc) (memLp_one_trunc ha)
  filter_upwards [ae_restrict_of_ae hslice, ae_restrict_mem measurableSet_Ioo] with t ht htmem
  have hset : volume.restrict (Set.Ioc (0 : ℝ) t) = volume.restrict (Set.Ioo (0 : ℝ) t) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  rw [IntegrableOn, hset]
  refine (ht.integrableOn (s := Set.Ioo (0 : ℝ) t)).congr_fun ?_ measurableSet_Ioo
  intro τ hτ
  obtain ⟨hτ0, hτt⟩ := hτ
  change trunc T c τ * trunc T a (t - τ) = a (t - τ) * c τ
  rw [trunc_apply (T := T) (Set.mem_Ioo.mpr ⟨hτ0, by linarith [htmem.2]⟩) c,
    trunc_apply (T := T) (Set.mem_Ioo.mpr ⟨by linarith, by linarith [htmem.2]⟩) a]
  ring

/-! ## Measurability and the pointwise triangle inequality (P10a Layer 0)

Two generic facts about `causalConv` that the P10a Neumann series needs and that the P10 layer
never had to state: the convolution of two measurable functions is measurable in the evaluation
point, and the causal integral obeys the triangle inequality against any integrable majorant of
its integrand. Neither mentions a frequency, a multiplier or a PDE; both join
`_formalization/deferrals.yaml#PROM-P10-causalconv`'s promotion inventory. -/

/-- **`causalConv` is measurable in the evaluation point.** The integrand, as a function of the
*pair* `(t, τ)`, is `Set.indicator {p | 0 < p.2 ∧ p.2 ≤ p.1} (fun p => a (p.1 − p.2) * c p.2)`;
that set is measurable, so `StronglyMeasurable.integral_prod_right'` integrates out `τ`.

Infrastructure for `ass:P10a-resolvent`'s own "measurable in `t` for each `k`" clause. -/
theorem measurable_causalConv {a c : ℝ → ℂ} (ha : Measurable a) (hc : Measurable c) :
    Measurable (causalConv a c) := by
  classical
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1} with hS
  have hSmeas : MeasurableSet S := by
    change MeasurableSet ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.2 ≤ p.1})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hprod : Measurable fun p : ℝ × ℝ => a (p.1 - p.2) * c p.2 :=
    (ha.comp (measurable_fst.sub measurable_snd)).mul (hc.comp measurable_snd)
  have hind : StronglyMeasurable
      (Set.indicator S fun p : ℝ × ℝ => a (p.1 - p.2) * c p.2) :=
    hprod.stronglyMeasurable.indicator hSmeas
  have hint : StronglyMeasurable fun t : ℝ =>
      ∫ τ : ℝ, Set.indicator S (fun p : ℝ × ℝ => a (p.1 - p.2) * c p.2) (t, τ) :=
    hind.integral_prod_right'
  have heq : (fun t : ℝ => ∫ τ : ℝ, Set.indicator S (fun p : ℝ × ℝ => a (p.1 - p.2) * c p.2) (t, τ))
      = causalConv a c := by
    funext t
    have hpt : ∀ τ : ℝ, Set.indicator S (fun p : ℝ × ℝ => a (p.1 - p.2) * c p.2) (t, τ)
        = Set.indicator (Set.Ioc (0 : ℝ) t) (fun τ => a (t - τ) * c τ) τ := by
      intro τ
      by_cases hτ : τ ∈ Set.Ioc (0 : ℝ) t
      · rw [Set.indicator_of_mem hτ, Set.indicator_of_mem (show (t, τ) ∈ S from ⟨hτ.1, hτ.2⟩)]
      · rw [Set.indicator_of_notMem hτ,
          Set.indicator_of_notMem (show (t, τ) ∉ S from fun h => hτ ⟨h.1, h.2⟩)]
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Ioc, causalConv_def]
  rw [← heq]
  exact hint.measurable

/-- **The triangle inequality under the causal convolution integral**, against an arbitrary
integrable majorant `g` of the integrand's norm on `(0,t]`:

`‖(a ∗ c)(t)‖ ≤ ∫_{(0,t]} g`.

This is the step the P10a induction (`eq:P10a-conv-bound`) and the P10a uniqueness argument
(`eq:P10a-uniq-ineq`) both spend; the majorant is supplied by the caller, so the lemma carries no
decay assumption of its own.

Regime: any real `t` (for `t ≤ 0` both sides are `0` resp. `≥ 0`). -/
theorem norm_causalConv_le_ae {a c : ℝ → ℂ} {g : ℝ → ℝ} {t : ℝ}
    (ha : Measurable a) (hc : Measurable c) (hg : IntegrableOn g (Set.Ioc 0 t))
    (hle : ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), ‖a (t - τ)‖ * ‖c τ‖ ≤ g τ) :
    ‖causalConv a c t‖ ≤ ∫ τ in Set.Ioc (0 : ℝ) t, g τ := by
  have hmeas : Measurable fun τ : ℝ => ‖a (t - τ) * c τ‖ :=
    ((ha.comp (measurable_const.sub measurable_id)).mul hc).norm
  have hle' : ∀ᵐ τ ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), ‖a (t - τ) * c τ‖ ≤ g τ := by
    filter_upwards [hle] with τ hτ
    rwa [norm_mul]
  have hnormInt : IntegrableOn (fun τ : ℝ => ‖a (t - τ) * c τ‖) (Set.Ioc 0 t) := by
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [hle'] with τ hτ
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc ‖causalConv a c t‖
      = ‖∫ τ in Set.Ioc (0 : ℝ) t, a (t - τ) * c τ‖ := by rw [causalConv_def]
    _ ≤ ∫ τ in Set.Ioc (0 : ℝ) t, ‖a (t - τ) * c τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ τ in Set.Ioc (0 : ℝ) t, g τ := integral_mono_ae hnormInt hg hle'

/-- The everywhere-hypothesis form of `norm_causalConv_le_ae`, which is what the
`eq:P10a-conv-bound` induction uses (its majorant is pointwise, not a.e.). -/
theorem norm_causalConv_le {a c : ℝ → ℂ} {g : ℝ → ℝ} {t : ℝ}
    (ha : Measurable a) (hc : Measurable c) (hg : IntegrableOn g (Set.Ioc 0 t))
    (hle : ∀ τ ∈ Set.Ioc (0 : ℝ) t, ‖a (t - τ)‖ * ‖c τ‖ ≤ g τ) :
    ‖causalConv a c t‖ ≤ ∫ τ in Set.Ioc (0 : ℝ) t, g τ :=
  norm_causalConv_le_ae ha hc hg
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hle))

/-! ## `lem:P10-conv-alg`(iii) — associativity -/

/-- Associativity for globally integrable functions vanishing on `(-∞,0]`, a.e. in the evaluation
point. This is Mathlib's `MeasureTheory.convolution_assoc` at `L = L₂ = L₃ = L₄ =
ContinuousLinearMap.mul ℂ ℂ`, whose `hL` is `mul_assoc`; the three `ConvolutionExistsAt` side
conditions come from `Integrable.ae_convolution_exists` and `Integrable.integrable_convolution`. -/
theorem causalConv_assoc_of_integrable {a c e : ℝ → ℂ}
    (ha : Integrable a volume) (hc : Integrable c volume) (he : Integrable e volume)
    (ha0 : ∀ r : ℝ, r ≤ 0 → a r = 0) (hc0 : ∀ r : ℝ, r ≤ 0 → c r = 0)
    (he0 : ∀ r : ℝ, r ≤ 0 → e r = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      causalConv (causalConv a c) e t = causalConv a (causalConv c e) t := by
  have hacfun : causalConv a c = convolution a c (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext fun t => causalConv_eq_convolution ha0 hc0 t
  have hcefun : causalConv c e = convolution c e (ContinuousLinearMap.mul ℂ ℂ) volume :=
    funext fun t => causalConv_eq_convolution hc0 he0 t
  have hac0 : ∀ r : ℝ, r ≤ 0 → causalConv a c r = 0 :=
    fun r hr => causalConv_eq_zero_of_nonpos a c hr
  have hce0 : ∀ r : ℝ, r ≤ 0 → causalConv c e r = 0 :=
    fun r hr => causalConv_eq_zero_of_nonpos c e hr
  have hfgk : ∀ᵐ x₀ ∂(volume : Measure ℝ),
      ConvolutionExistsAt (fun x => ‖a x‖)
        (convolution (fun x => ‖c x‖) (fun x => ‖e x‖) (ContinuousLinearMap.mul ℝ ℝ) volume)
        x₀ (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ha.norm.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ)
      (hc.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) he.norm)
  filter_upwards [hfgk] with x₀ hx₀
  have hleft : causalConv (causalConv a c) e x₀
      = convolution (convolution a c (ContinuousLinearMap.mul ℂ ℂ) volume) e
          (ContinuousLinearMap.mul ℂ ℂ) volume x₀ := by
    rw [← hacfun]
    exact causalConv_eq_convolution hac0 he0 x₀
  have hright : causalConv a (causalConv c e) x₀
      = convolution a (convolution c e (ContinuousLinearMap.mul ℂ ℂ) volume)
          (ContinuousLinearMap.mul ℂ ℂ) volume x₀ := by
    rw [← hcefun]
    exact causalConv_eq_convolution ha0 hce0 x₀
  rw [hleft, hright]
  exact convolution_assoc (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
    (ContinuousLinearMap.mul ℂ ℂ) (ContinuousLinearMap.mul ℂ ℂ)
    (fun x y z => mul_assoc x y z)
    ha.aestronglyMeasurable hc.aestronglyMeasurable he.aestronglyMeasurable
    (ha.ae_convolution_exists (L := ContinuousLinearMap.mul ℂ ℂ) hc)
    (hc.norm.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) he.norm)
    hx₀

/-- **`lem:P10-conv-alg`(iii).** For `a, c, e ∈ L¹((0,T))`, `(a∗c)∗e = a∗(c∗e)` a.e. on `(0,T)`.

Truncation reduces this to `causalConv_assoc_of_integrable`; the two nested reduction lemmas are
what makes the reduction exact, and the `Ioc → Ioo` step inside them is what makes it correct at
the endpoint. -/
theorem causalConv_assoc {T : ℝ} {a c e : ℝ → ℂ}
    (ha : IntegrableOn a (Set.Ioo 0 T)) (hc : IntegrableOn c (Set.Ioo 0 T))
    (he : IntegrableOn e (Set.Ioo 0 T)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) T)),
      causalConv (causalConv a c) e t = causalConv a (causalConv c e) t := by
  have hbase := causalConv_assoc_of_integrable (integrable_trunc ha) (integrable_trunc hc)
    (integrable_trunc he) (fun r hr => trunc_nonpos hr a) (fun r hr => trunc_nonpos hr c)
    (fun r hr => trunc_nonpos hr e)
  filter_upwards [ae_restrict_of_ae hbase, ae_restrict_mem measurableSet_Ioo] with t ht htmem
  rw [causalConv_causalConv_trunc htmem a c e, causalConv_trunc_causalConv htmem a c e]
  exact ht

end Volterra.Resolvent
