/-
# Four devices for uniform convergence of complex-valued families

Mathlib carries the uniform algebra of a uniform *group* (`TendstoUniformlyOn.add`), the
Weierstrass M-test over the `Finset` filter (`tendstoUniformlyOn_tsum`) and the derivative-passage
theorem (`hasDerivAt_of_tendstoUniformlyOn`).  What it does not carry, and what a dominated
passage to the limit *uniform in a parameter* needs, is the multiplicative and infinite-sum
algebra:

* `tendstoUniformlyOn_of_norm_sub_le` — a vanishing uniform perturbation does not change a
  uniform limit;
* `tendstoUniformlyOn_const_mul`, `tendstoUniformlyOn_mul_of_bounded` — products, the second being
  the genuine one: `ℂ` is not a uniform multiplicative group, so a product of uniform limits needs
  a bound on the two limits;
* `tendstoUniformlyOn_finset_sum` — finite sums;
* `tendstoUniformlyOn_tsum_of_dominated` — **the uniform Tannery theorem**: termwise uniform
  convergence plus one summable majorant valid at every parameter gives uniform convergence of the
  sums.  This is the exact analogue of `tendsto_tsum_of_dominated_convergence` with `Tendsto`
  replaced by `TendstoUniformlyOn` throughout.

**General-purpose, and staged for promotion.**  Nothing here mentions Landau damping; all four
belong beside `Mathlib/Analysis/Normed/Group/FunctionSeries.lean` in `AnalysisBase`.  They are
stated at `ℂ` rather than at a general normed field because every call site in this repository is
complex-valued and the elaborator is cheaper for it; the proofs use nothing beyond
`NormedField`/`NormedAddCommGroup`.  See `_formalization/analysisbase_promotion_ledger.md`.

Interval and regime: an arbitrary filter `l` on the family index, an arbitrary set `S` of the
parameter, no topology on the parameter type.
-/
import Mathlib

namespace LandauDamping

open Filter Set
open scoped Topology

section UniformConvergence

variable {iota kappa : Type*} {l : Filter iota} {S : Set kappa}

/-- **A vanishing uniform perturbation preserves a uniform limit.**

If `F i → G` uniformly on `S` and `F' i` is eventually within the scalar `c i` of `F i` at every
point of `S`, with `c i → 0`, then `F' i → G` uniformly on `S`. -/
theorem tendstoUniformlyOn_of_norm_sub_le {F F' : iota → kappa → ℂ} {G : kappa → ℂ} {c : iota → ℝ}
    (h : TendstoUniformlyOn F G l S) (hc : Tendsto c l (𝓝 0))
    (hle : ∀ᶠ i in l, ∀ x ∈ S, ‖F' i x - F i x‖ ≤ c i) :
    TendstoUniformlyOn F' G l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro delta hdelta
  have hchalf : ∀ᶠ i in l, c i < delta / 2 :=
    (tendsto_order.1 hc).2 (delta / 2) (by positivity)
  filter_upwards [h (delta / 2) (by positivity), hchalf, hle] with i hi hci hlei x hx
  have hstep : dist (F i x) (F' i x) < delta / 2 := by
    rw [dist_eq_norm']
    exact lt_of_le_of_lt (hlei x hx) hci
  calc dist (G x) (F' i x) ≤ dist (G x) (F i x) + dist (F i x) (F' i x) := dist_triangle _ _ _
    _ < delta / 2 + delta / 2 := add_lt_add (hi x hx) hstep
    _ = delta := by ring

/-- **A family that does not move converges uniformly to itself.**  The degenerate factor of every
product below in which only one side carries the index. -/
theorem tendstoUniformlyOn_of_const {F : kappa → ℂ} :
    TendstoUniformlyOn (fun (_ : iota) => F) F l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro delta hdelta
  filter_upwards with i x _
  simpa using hdelta

/-- **Uniform convergence survives multiplication by a fixed scalar.** -/
theorem tendstoUniformlyOn_const_mul {F : iota → kappa → ℂ} {G : kappa → ℂ}
    (h : TendstoUniformlyOn F G l S) (c : ℂ) :
    TendstoUniformlyOn (fun i x => c * F i x) (fun x => c * G x) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro delta hdelta
  have hden : (0 : ℝ) < ‖c‖ + 1 := by positivity
  filter_upwards [h (delta / (‖c‖ + 1)) (by positivity)] with i hi x hx
  have hdist : dist (c * G x) (c * F i x) = ‖c‖ * dist (G x) (F i x) := by
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
  rw [hdist]
  have hlt := hi x hx
  have hstep : ‖c‖ * dist (G x) (F i x) ≤ ‖c‖ * (delta / (‖c‖ + 1)) :=
    mul_le_mul_of_nonneg_left hlt.le (norm_nonneg c)
  refine lt_of_le_of_lt hstep ?_
  rw [mul_div_assoc', div_lt_iff₀ hden]
  nlinarith [norm_nonneg c]

/-- **A product of uniform limits, with the limits bounded.**

`ℂ` is not a uniform multiplicative group, so the analogue of `TendstoUniformlyOn.add` is false
without a bound: the hypothesis is that both limits are bounded by a single constant on `S`. -/
theorem tendstoUniformlyOn_mul_of_bounded {F₁ F₂ : iota → kappa → ℂ} {G₁ G₂ : kappa → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h₁ : TendstoUniformlyOn F₁ G₁ l S) (h₂ : TendstoUniformlyOn F₂ G₂ l S)
    (hb₁ : ∀ x ∈ S, ‖G₁ x‖ ≤ B) (hb₂ : ∀ x ∈ S, ‖G₂ x‖ ≤ B) :
    TendstoUniformlyOn (fun i x => F₁ i x * F₂ i x) (fun x => G₁ x * G₂ x) l S := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro delta hdelta
  have hden : (0 : ℝ) < 2 * (1 + 2 * B) := by linarith
  set r : ℝ := min 1 (delta / (2 * (1 + 2 * B))) with hrdef
  have hrpos : 0 < r := lt_min zero_lt_one (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : r * (1 + 2 * B) ≤ delta / 2 := by
    have hle : r ≤ delta / (2 * (1 + 2 * B)) := min_le_right _ _
    have hpos : (0 : ℝ) < 1 + 2 * B := by linarith
    calc r * (1 + 2 * B) ≤ (delta / (2 * (1 + 2 * B))) * (1 + 2 * B) :=
          mul_le_mul_of_nonneg_right hle hpos.le
      _ = delta / 2 := by field_simp
  filter_upwards [h₁ r hrpos, h₂ r hrpos] with i hi₁ hi₂ x hx
  have e₁ : ‖F₁ i x - G₁ x‖ < r := by
    have := hi₁ x hx; rwa [dist_eq_norm'] at this
  have e₂ : ‖F₂ i x - G₂ x‖ < r := by
    have := hi₂ x hx; rwa [dist_eq_norm'] at this
  have hb1x := hb₁ x hx
  have hb2x := hb₂ x hx
  have key : ‖F₁ i x * F₂ i x - G₁ x * G₂ x‖
      ≤ ‖F₁ i x - G₁ x‖ * ‖F₂ i x - G₂ x‖ + ‖F₁ i x - G₁ x‖ * ‖G₂ x‖
        + ‖G₁ x‖ * ‖F₂ i x - G₂ x‖ := by
    have hid : F₁ i x * F₂ i x - G₁ x * G₂ x
        = (F₁ i x - G₁ x) * (F₂ i x - G₂ x) + (F₁ i x - G₁ x) * G₂ x
          + G₁ x * (F₂ i x - G₂ x) := by ring
    rw [hid]
    calc ‖(F₁ i x - G₁ x) * (F₂ i x - G₂ x) + (F₁ i x - G₁ x) * G₂ x
            + G₁ x * (F₂ i x - G₂ x)‖
        ≤ ‖(F₁ i x - G₁ x) * (F₂ i x - G₂ x) + (F₁ i x - G₁ x) * G₂ x‖
            + ‖G₁ x * (F₂ i x - G₂ x)‖ := norm_add_le _ _
      _ ≤ ‖(F₁ i x - G₁ x) * (F₂ i x - G₂ x)‖ + ‖(F₁ i x - G₁ x) * G₂ x‖
            + ‖G₁ x * (F₂ i x - G₂ x)‖ := by
          have := norm_add_le ((F₁ i x - G₁ x) * (F₂ i x - G₂ x)) ((F₁ i x - G₁ x) * G₂ x)
          linarith
      _ = ‖F₁ i x - G₁ x‖ * ‖F₂ i x - G₂ x‖ + ‖F₁ i x - G₁ x‖ * ‖G₂ x‖
            + ‖G₁ x‖ * ‖F₂ i x - G₂ x‖ := by
          rw [norm_mul, norm_mul, norm_mul]
  have h1 : ‖F₁ i x - G₁ x‖ * ‖F₂ i x - G₂ x‖ ≤ r * 1 :=
    mul_le_mul e₁.le (le_trans e₂.le hr1) (norm_nonneg _) hrpos.le
  have h2 : ‖F₁ i x - G₁ x‖ * ‖G₂ x‖ ≤ r * B :=
    mul_le_mul e₁.le hb2x (norm_nonneg _) hrpos.le
  have h3 : ‖G₁ x‖ * ‖F₂ i x - G₂ x‖ ≤ r * B := by
    have := mul_le_mul hb1x e₂.le (norm_nonneg _) hB
    rw [mul_comm B r] at this
    exact this
  rw [dist_eq_norm']
  nlinarith [key, h1, h2, h3, hr2, hdelta]

/-- **Uniform convergence of a finite sum.** -/
theorem tendstoUniformlyOn_finset_sum {beta : Type*} (s : Finset beta)
    {F : beta → iota → kappa → ℂ} {G : beta → kappa → ℂ}
    (h : ∀ b ∈ s, TendstoUniformlyOn (F b) (G b) l S) :
    TendstoUniformlyOn (fun i x => ∑ b ∈ s, F b i x) (fun x => ∑ b ∈ s, G b x) l S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Metric.tendstoUniformlyOn_iff]
      intro delta hdelta
      filter_upwards with i x _
      simpa using hdelta
  | insert b s hb ih =>
      have hb' : TendstoUniformlyOn (F b) (G b) l S := h b (Finset.mem_insert_self b s)
      have hrest : TendstoUniformlyOn (fun i x => ∑ c ∈ s, F c i x)
          (fun x => ∑ c ∈ s, G c x) l S :=
        ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
      have hsum := hb'.add hrest
      rw [Metric.tendstoUniformlyOn_iff] at hsum ⊢
      intro delta hdelta
      filter_upwards [hsum delta hdelta] with i hi x hx
      have := hi x hx
      simpa only [Finset.sum_insert hb, Pi.add_apply] using this

/-- **The uniform Tannery theorem.**  Termwise uniform convergence together with a single
summable majorant, valid at every parameter of `S` for the whole family and for the limit, gives
uniform convergence of the sums.

This is `tendsto_tsum_of_dominated_convergence` with `Tendsto` replaced by `TendstoUniformlyOn`;
the proof is the same three-epsilon split, with the tail estimate now parameter-free by
construction. -/
theorem tendstoUniformlyOn_tsum_of_dominated {beta : Type*}
    {f : iota → kappa → beta → ℂ} {g : kappa → beta → ℂ} {u : beta → ℝ}
    (hu : Summable u)
    (hf : ∀ᶠ i in l, ∀ x ∈ S, ∀ b, ‖f i x b‖ ≤ u b)
    (hg : ∀ x ∈ S, ∀ b, ‖g x b‖ ≤ u b)
    (hterm : ∀ b, TendstoUniformlyOn (fun i x => f i x b) (fun x => g x b) l S) :
    TendstoUniformlyOn (fun i x => ∑' b, f i x b) (fun x => ∑' b, g x b) l S := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro delta hdelta
  obtain ⟨L, hL⟩ : ∃ L : Finset beta, ∑' b : {x : beta // x ∉ L}, u (b : beta) < delta / 4 :=
    ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero u)).2 (delta / 4) (by positivity)).exists
  have hcore : TendstoUniformlyOn (fun i x => ∑ b ∈ L, f i x b)
      (fun x => ∑ b ∈ L, g x b) l S :=
    tendstoUniformlyOn_finset_sum L (fun b _ => hterm b)
  rw [Metric.tendstoUniformlyOn_iff] at hcore
  filter_upwards [hf, hcore (delta / 4) (by positivity)] with i hfi hcorei x hx
  have hfsum : Summable (fun b => f i x b) :=
    Summable.of_norm_bounded hu (hfi x hx)
  have hgsum : Summable (fun b => g x b) :=
    Summable.of_norm_bounded hu (hg x hx)
  have hfnorm : Summable (fun b => ‖f i x b‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hfi x hx) hu
  have hgnorm : Summable (fun b => ‖g x b‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hg x hx) hu
  have hftail : ‖∑' b : {y : beta // y ∉ L}, f i x (b : beta)‖ < delta / 4 := by
    refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (hfnorm.subtype _)) ?_
    refine lt_of_le_of_lt ((hfnorm.subtype _).tsum_le_tsum
      (fun b => hfi x hx (b : beta)) (hu.subtype _)) hL
  have hgtail : ‖∑' b : {y : beta // y ∉ L}, g x (b : beta)‖ < delta / 4 := by
    refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (hgnorm.subtype _)) ?_
    refine lt_of_le_of_lt ((hgnorm.subtype _).tsum_le_tsum
      (fun b => hg x hx (b : beta)) (hu.subtype _)) hL
  have hfsplit : ∑' b, f i x b
      = ∑ b ∈ L, f i x b + ∑' b : {y : beta // y ∉ L}, f i x (b : beta) :=
    (hfsum.sum_add_tsum_compl).symm
  have hgsplit : ∑' b, g x b
      = ∑ b ∈ L, g x b + ∑' b : {y : beta // y ∉ L}, g x (b : beta) :=
    (hgsum.sum_add_tsum_compl).symm
  have hcorex : dist (∑ b ∈ L, g x b) (∑ b ∈ L, f i x b) < delta / 4 := hcorei x hx
  rw [dist_eq_norm', hfsplit, hgsplit]
  have hid : (∑ b ∈ L, f i x b + ∑' b : {y : beta // y ∉ L}, f i x (b : beta))
      - (∑ b ∈ L, g x b + ∑' b : {y : beta // y ∉ L}, g x (b : beta))
      = (∑ b ∈ L, f i x b - ∑ b ∈ L, g x b)
        + (∑' b : {y : beta // y ∉ L}, f i x (b : beta))
        - (∑' b : {y : beta // y ∉ L}, g x (b : beta)) := by ring
  rw [hid]
  have hcorex' : ‖∑ b ∈ L, f i x b - ∑ b ∈ L, g x b‖ < delta / 4 := by
    rwa [dist_eq_norm'] at hcorex
  calc ‖(∑ b ∈ L, f i x b - ∑ b ∈ L, g x b)
          + (∑' b : {y : beta // y ∉ L}, f i x (b : beta))
          - (∑' b : {y : beta // y ∉ L}, g x (b : beta))‖
      ≤ ‖(∑ b ∈ L, f i x b - ∑ b ∈ L, g x b)
            + (∑' b : {y : beta // y ∉ L}, f i x (b : beta))‖
          + ‖∑' b : {y : beta // y ∉ L}, g x (b : beta)‖ := norm_sub_le _ _
    _ ≤ ‖∑ b ∈ L, f i x b - ∑ b ∈ L, g x b‖
          + ‖∑' b : {y : beta // y ∉ L}, f i x (b : beta)‖
          + ‖∑' b : {y : beta // y ∉ L}, g x (b : beta)‖ := by
        have := norm_add_le (∑ b ∈ L, f i x b - ∑ b ∈ L, g x b)
          (∑' b : {y : beta // y ∉ L}, f i x (b : beta))
        linarith
    _ < delta := by linarith

end UniformConvergence

end LandauDamping
