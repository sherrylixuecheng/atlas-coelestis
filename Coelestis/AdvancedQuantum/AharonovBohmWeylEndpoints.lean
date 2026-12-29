import Coelestis.AdvancedQuantum.AharonovBohmIntegerOrder
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# QA-11 · Aharonov–Bohm channels: limit point at infinity, global second solution, Weyl classification

At normalized flux `α` the channel `m` has radial operator `τ_ν f = −f'' − f'/r + ν² f/r²` on
`L²((0, ∞), r dr)` with `ν = |m − α| ≥ 0`; `τ_ν f = k² f` is `abRadialKinetic ν f = k² r² f`.
Rounds 9–10 (`AharonovBohmChannelDomain`, `AharonovBohmIntegerOrder`) classified the puncture
`r = 0`; at integer order only in Weyl's local form, because the reduction-of-order second
solution `y = J ∫ ds/(s J²)` was defined only below the first zero of `J_ν(k·)`. This module
treats the other endpoint and removes the local restriction.

* **Global existence (helpers).** The first-order system `(f, f')' = v(t, (f, f'))` with the
  coefficients frozen at `max t a` is Lipschitz with one constant at every time; Picard–Lindelöf
  solutions of uniform length are glued step by step and agree by uniqueness, giving a solution
  on `(t₀ − h, ∞)` (`abLinear_right_exists`, the SP-13 argument re-derived). Uniqueness on
  `(A, ∞)`, `A > 0`, is Mathlib's `ODE_solution_unique_of_mem_Ioo` (`abSol_unique`). Gluing this
  solution to `y` at one point (`abSol_glue`) extends `y` to a global solution `Y` with
  Wronskian `r (J Y' − J' Y) ≡ 1` (`abGlobal_Y`).
* **QA-11.10.** For `k > 0`, no nonzero solution on `(T, ∞)` is in `L²` near `∞` (limit point at
  `∞`): by round 4, `√r f = A cos kr + B sin kr + O(1/r)` with `(A, B) ≠ 0`, and
  `∫_c^x (A cos + B sin)² ≥ (A² + B²)(x − c)/2 − const`.
* **`ab_channel_limit_point_infty_zero_energy`.** At `k = 0`, `r^ν` is a solution that is not `L²` near `∞` (limit point).
* **`ab_channel_global_existence`.** Global existence for every initial value problem at `r₀ > 0`; uniqueness on
  `(T, ∞)`, `T ≥ 0`.
* **`ab_channel_global_second_solution`.** The global second solution `Y` at every order `ν ≥ 0` (integer orders included):
  Wronskian `1` with `J_ν`, `|Y| ≍ r^{−ν}` (`ν > 0`) or `−log r` (`ν = 0`) at `0⁺`, and every
  solution on `(T, ∞)` is `a J_ν + b Y`.
* **QA-11.11.** Global form of `ab_channel_limit_point_circle_all`: every global solution is in `L²((0, 1], r dr)` iff
  `ν < 1`.
* **QA-11.12.** Weyl classification of each channel, pointwise: limit circle at `0` iff `ν < 1`,
  limit point at `∞`, no nonzero solution in `L²((0, ∞), r dr)`.

Not covered: deficiency indices, self-adjointness and self-adjoint extensions (Weyl's
alternative and the `L²` operator theory are not in Mathlib); identification of `Y` with Bessel
`Y_ν`; a global existence theorem for general linear equations with continuous coefficients
(only the channel equation is treated: to the right by Picard–Lindelöf, towards `0` by the
reduction-of-order basis).

Sources: as rounds 9–10 (D. Fermi, arXiv:2407.15115, §3.1; DLMF §10.2, 10.7, 10.17 for the
oscillatory behaviour at infinity). Catalogue ids: QA-11.10–QA-11.12 (proposed); the other results are unnumbered. Written by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set Metric MeasureTheory
open scoped Topology NNReal

namespace Coelestis.AdvancedQuantum

/-! ### Global existence and uniqueness for the radial equation on `[a, ∞)` -/

section GenericLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Local existence with a uniform step for a field that is `K`-Lipschitz at every time and
vanishes at `0` (Picard–Lindelöf on the ball of radius `‖x‖ + 1`; the argument of SP-13's
`linear_local_exists`, re-derived here because that lemma is private). -/
theorem abLinear_local_exists (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hzero : ∀ t, v t 0 = 0) (s : ℝ) (x : E) :
    ∃ α : ℝ → E, α s = x ∧ ∀ t ∈ Ioo (s - 2 * (1 / (4 * ((K : ℝ) + 1))))
      (s + 2 * (1 / (4 * ((K : ℝ) + 1)))), HasDerivAt α (v t (α t)) t := by
  set ρ : ℝ := 2 * (1 / (4 * ((K : ℝ) + 1))) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρK : (K : ℝ) * ρ ≤ 1 / 2 := by
    rw [hρ, show (2 : ℝ) * (1 / (4 * ((K : ℝ) + 1))) = 1 / (2 * ((K : ℝ) + 1)) by
      field_simp; ring, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [K.coe_nonneg]
  let t₀ : Icc (s - ρ) (s + ρ) := ⟨s, by constructor <;> linarith⟩
  have hf : IsPicardLindelof v t₀ x (‖x‖₊ + 1) 0 (K * (2 * ‖x‖₊ + 1)) K := by
    refine ⟨fun t _ => (hLip t).lipschitzOnWith, fun y _ => (hcont y).continuousOn, ?_, ?_⟩
    · intro t _ y hy
      have h1 : ‖v t y‖ ≤ K * ‖y‖ := by
        simpa [hzero, dist_zero_right] using (hLip t).dist_le_mul y 0
      have h2 : ‖y‖ ≤ 2 * ‖x‖ + 1 := by
        have hd : dist y x ≤ ‖x‖ + 1 := by
          have := mem_closedBall.1 hy
          push_cast at this
          exact this
        rw [dist_eq_norm] at hd
        have := norm_le_norm_add_norm_sub' y x
        linarith
      push_cast
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    · have hmax : max ((s + ρ) - s) (s - (s - ρ)) = ρ := by simp
      simp only [t₀, hmax]
      push_cast
      have hx : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
  obtain ⟨α, hα0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

/-- Gluing two curves with the same value and derivative at `s`. -/
theorem abPiecewise_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {s : ℝ} {d : F} (hf : HasDerivAt f d s) (hg : HasDerivAt g d s)
    (hfg : f s = g s) : HasDerivAt (fun t => if t ≤ s then f t else g t) d s := by
  have hL : HasDerivWithinAt (fun t => if t ≤ s then f t else g t) d (Iic s) s :=
    hf.hasDerivWithinAt.congr (fun u hu => by simp [mem_Iic.1 hu]) (by simp)
  have hR : HasDerivWithinAt (fun t => if t ≤ s then f t else g t) d (Ici s) s := by
    refine hg.hasDerivWithinAt.congr (fun u hu => ?_) (by simp [hfg])
    rcases eq_or_lt_of_le (mem_Ici.1 hu) with h' | h'
    · subst h'; simp [hfg]
    · simp [not_le.2 h']
  have := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **Global existence to the right** for a linear field that is `K`-Lipschitz at every time:
the local solutions of uniform length are glued step by step, and the solutions on growing
intervals agree by uniqueness (`ODE_solution_unique_of_mem_Ioo`). -/
theorem abLinear_right_exists (v : ℝ → E → E) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K (v t))
    (hcont : ∀ x, Continuous fun t => v t x) (hzero : ∀ t, v t 0 = 0) (s : ℝ) (x : E) :
    ∃ α : ℝ → E, α s = x ∧
      ∀ t, s - 1 / (4 * ((K : ℝ) + 1)) < t → HasDerivAt α (v t (α t)) t := by
  set h : ℝ := 1 / (4 * ((K : ℝ) + 1)) with hh
  have hpos : 0 < h := by positivity
  have step : ∀ n : ℕ, ∃ α : ℝ → E, α s = x ∧
      ∀ t ∈ Ioo (s - h) (s + ((n : ℝ) + 1) * h), HasDerivAt α (v t (α t)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨α, h0, hα⟩ := abLinear_local_exists v K hLip hcont hzero s x
      rw [← hh] at hα
      refine ⟨α, h0, fun t ht => hα t ⟨?_, ?_⟩⟩
      · linarith [ht.1]
      · have := ht.2; push_cast at this; linarith
    | succ n ih =>
      obtain ⟨α, h0, hα⟩ := ih
      set s' : ℝ := s + (n : ℝ) * h with hs'
      have hn0 : 0 ≤ (n : ℝ) * h := by positivity
      have hss : s ≤ s' := by linarith
      obtain ⟨β, hβs, hβ⟩ := abLinear_local_exists v K hLip hcont hzero s' (α s')
      rw [← hh] at hβ
      have hαs : HasDerivAt α (v s' (α s')) s' := hα s' ⟨by linarith, by linarith⟩
      refine ⟨fun t => if t ≤ s' then α t else β t, by simp [hss, h0], ?_⟩
      intro t ht
      have ht2 : t < s' + 2 * h := by have := ht.2; push_cast at this; linarith
      rcases lt_trichotomy t s' with hlt | heq | hgt
      · have hev : (fun t => if t ≤ s' then α t else β t) =ᶠ[𝓝 t] α := by
          filter_upwards [Iio_mem_nhds hlt] with u hu
          simp [le_of_lt (mem_Iio.1 hu)]
        have hd := hα t ⟨ht.1, by linarith⟩
        simpa [le_of_lt hlt] using hd.congr_of_eventuallyEq hev
      · rw [heq]
        have hβd := hβ s' ⟨by linarith, by linarith⟩
        rw [hβs] at hβd
        simpa using abPiecewise_hasDerivAt hαs hβd hβs.symm
      · have hev : (fun t => if t ≤ s' then α t else β t) =ᶠ[𝓝 t] β := by
          filter_upwards [Ioi_mem_nhds hgt] with u hu
          simp [not_le.2 (mem_Ioi.1 hu)]
        have hd := hβ t ⟨by linarith, by linarith⟩
        simpa [not_le.2 hgt] using hd.congr_of_eventuallyEq hev
  choose α hα0 hα using step
  have hagree : ∀ n m : ℕ, ∀ t, s - h < t → t < s + (((min n m : ℕ) : ℝ) + 1) * h →
      α n t = α m t := by
    intro n m t ht1 ht2
    have hn : (((min n m : ℕ) : ℝ) + 1) * h ≤ ((n : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (min_le_left n m) 1)
        hpos.le
    have hm : (((min n m : ℕ) : ℝ) + 1) * h ≤ ((m : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (min_le_right n m) 1)
        hpos.le
    have hmpos : 0 < (((min n m : ℕ) : ℝ) + 1) * h := by positivity
    exact ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => univ) (K := K)
      (fun t _ => (hLip t).lipschitzOnWith) (t₀ := s) ⟨by linarith, by linarith⟩
      (fun u hu => ⟨hα n u ⟨hu.1, lt_of_lt_of_le hu.2 (by linarith)⟩, trivial⟩)
      (fun u hu => ⟨hα m u ⟨hu.1, lt_of_lt_of_le hu.2 (by linarith)⟩, trivial⟩)
      (by rw [hα0, hα0]) ⟨ht1, ht2⟩
  let N : ℝ → ℕ := fun t => ⌈(t - s) / h⌉₊ + 1
  have hN : ∀ t, t + h < s + ((N t : ℝ) + 1) * h := by
    intro t
    have h1 : (t - s) / h ≤ ⌈(t - s) / h⌉₊ := Nat.le_ceil _
    have h2 : t - s ≤ (⌈(t - s) / h⌉₊ : ℝ) * h := by rwa [div_le_iff₀ hpos] at h1
    simp only [N]
    push_cast
    nlinarith
  refine ⟨fun t => α (N t) t, hα0 _, fun t ht => ?_⟩
  have hev : (fun t => α (N t) t) =ᶠ[𝓝 t] α (N t) := by
    filter_upwards [Ioi_mem_nhds ht, Iio_mem_nhds (show t < t + h by linarith)] with u hu1 hu2
    refine hagree _ _ u hu1 ?_
    rcases min_choice (N u) (N t) with hmin | hmin <;> rw [hmin]
    · linarith [hN u]
    · linarith [hN t, mem_Iio.1 hu2]
  exact (hα (N t) t ⟨ht, by linarith [hN t]⟩).congr_of_eventuallyEq hev

end GenericLinear

/-- The radial equation as a first-order system `(f, f')' = v(t, (f, f'))`, with the
coefficients frozen at `max t a`; it agrees with the true system for `t ≥ a`. -/
noncomputable def abTruncField (ν k a t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, -(x.2 / max t a) + (ν ^ 2 / max t a ^ 2 - k ^ 2) * x.1)

theorem abTruncField_lipschitz (ν k a : ℝ) (ha : 0 < a) (t : ℝ) :
    LipschitzWith (Real.toNNReal (1 + 1 / a + (ν ^ 2 / a ^ 2 + k ^ 2)))
      (abTruncField ν k a t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hm : a ≤ max t a := le_max_right _ _
  have hm0 : 0 < max t a := lt_of_lt_of_le ha hm
  have hK0 : 0 ≤ 1 + 1 / a + (ν ^ 2 / a ^ 2 + k ^ 2) := by positivity
  rw [Real.coe_toNNReal _ hK0]
  simp only [abTruncField, Prod.dist_eq, Real.dist_eq]
  have hd1 : |x.1 - y.1| ≤ max |x.1 - y.1| |x.2 - y.2| := le_max_left _ _
  have hd2 : |x.2 - y.2| ≤ max |x.1 - y.1| |x.2 - y.2| := le_max_right _ _
  have hD0 : 0 ≤ max |x.1 - y.1| |x.2 - y.2| := le_trans (abs_nonneg _) hd1
  have hinv : 1 / max t a ≤ 1 / a := one_div_le_one_div_of_le ha hm
  have hinv0 : 0 < 1 / max t a := one_div_pos.2 hm0
  have hc : |ν ^ 2 / max t a ^ 2 - k ^ 2| ≤ ν ^ 2 / a ^ 2 + k ^ 2 := by
    have h1 : ν ^ 2 / max t a ^ 2 ≤ ν ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (pow_le_pow_left₀ ha.le hm 2)
    have h2 : 0 ≤ ν ^ 2 / max t a ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg k]
  have ha0 : 0 ≤ 1 / a := by positivity
  have hc0 : 0 ≤ ν ^ 2 / a ^ 2 + k ^ 2 := by positivity
  apply max_le
  · nlinarith
  · have e : -(x.2 / max t a) + (ν ^ 2 / max t a ^ 2 - k ^ 2) * x.1 -
        (-(y.2 / max t a) + (ν ^ 2 / max t a ^ 2 - k ^ 2) * y.1) =
        -((x.2 - y.2) * (1 / max t a)) + (ν ^ 2 / max t a ^ 2 - k ^ 2) * (x.1 - y.1) := by ring
    rw [e]
    calc |-((x.2 - y.2) * (1 / max t a)) + (ν ^ 2 / max t a ^ 2 - k ^ 2) * (x.1 - y.1)|
        ≤ |(x.2 - y.2) * (1 / max t a)| + |(ν ^ 2 / max t a ^ 2 - k ^ 2) * (x.1 - y.1)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_neg]
      _ = |x.2 - y.2| * (1 / max t a) + |ν ^ 2 / max t a ^ 2 - k ^ 2| * |x.1 - y.1| := by
          rw [abs_mul, abs_mul, abs_of_pos hinv0]
      _ ≤ max |x.1 - y.1| |x.2 - y.2| * (1 / a) +
          (ν ^ 2 / a ^ 2 + k ^ 2) * max |x.1 - y.1| |x.2 - y.2| := by
          gcongr
      _ ≤ (1 + 1 / a + (ν ^ 2 / a ^ 2 + k ^ 2)) * max |x.1 - y.1| |x.2 - y.2| := by nlinarith

theorem abTruncField_cont (ν k a : ℝ) (ha : 0 < a) (x : ℝ × ℝ) :
    Continuous fun t => abTruncField ν k a t x := by
  have hm : Continuous fun t : ℝ => max t a := continuous_id.max continuous_const
  have hne : ∀ t : ℝ, max t a ≠ 0 := fun t => (lt_of_lt_of_le ha (le_max_right t a)).ne'
  unfold abTruncField
  refine continuous_const.prodMk ?_
  exact ((continuous_const.div hm hne).neg).add
    (((continuous_const.div (hm.pow 2) fun t => pow_ne_zero 2 (hne t)).sub
      continuous_const).mul continuous_const)

/-- A solution of the channel equation on `(A, ∞)`, packed as `(f, f')`, solves the truncated
first-order system there. -/
theorem abSol_vec (ν k : ℝ) {A : ℝ} (hA : 0 < A) {u : ℝ → ℝ}
    (hu : ∀ t, A < t → DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ (deriv u) t ∧
      abRadialKinetic ν u t = k ^ 2 * t ^ 2 * u t) {t : ℝ} (ht : A < t) :
    HasDerivAt (fun t => (u t, deriv u t)) (abTruncField ν k A t (u t, deriv u t)) t := by
  obtain ⟨hd, hd2, hR⟩ := hu t ht
  have hta : max t A = t := max_eq_left ht.le
  have ht0 : t ≠ 0 := (lt_trans hA ht).ne'
  convert hd.hasDerivAt.prodMk hd2.hasDerivAt using 1
  refine Prod.ext ?_ ?_
  · simp [abTruncField]
  · simp only [abTruncField, hta]
    unfold abRadialKinetic at hR
    have key : deriv (deriv u) t =
        (-(t * deriv u t) + ν ^ 2 * u t - k ^ 2 * t ^ 2 * u t) / t ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 ht0)]; linear_combination -hR
    rw [key]
    field_simp
    ring

/-- **Uniqueness on `(A, ∞)`, `A > 0`.** Two solutions with the same value and derivative at one
point `r₁ > A` agree on `(A, ∞)` (Mathlib's `ODE_solution_unique_of_mem_Ioo` for the truncated
system, which is globally Lipschitz). -/
theorem abSol_unique (ν k : ℝ) {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (hf : ∀ t, A < t → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      abRadialKinetic ν f t = k ^ 2 * t ^ 2 * f t)
    (hg : ∀ t, A < t → DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧
      abRadialKinetic ν g t = k ^ 2 * t ^ 2 * g t)
    {r₁ : ℝ} (hr₁ : A < r₁) (h0 : f r₁ = g r₁) (h1 : deriv f r₁ = deriv g r₁) :
    ∀ r, A < r → f r = g r := by
  intro r hr
  have hB : r ∈ Ioo A (max r r₁ + 1) := ⟨hr, by linarith [le_max_left r r₁]⟩
  have := ODE_solution_unique_of_mem_Ioo (v := abTruncField ν k A) (s := fun _ => univ)
    (K := Real.toNNReal (1 + 1 / A + (ν ^ 2 / A ^ 2 + k ^ 2)))
    (fun t _ => (abTruncField_lipschitz ν k A hA t).lipschitzOnWith)
    (t₀ := r₁) ⟨hr₁, by linarith [le_max_right r r₁]⟩
    (fun t ht => ⟨abSol_vec ν k hA hf ht.1, trivial⟩)
    (fun t ht => ⟨abSol_vec ν k hA hg ht.1, trivial⟩) (by rw [h0, h1]) hB
  exact congrArg Prod.fst this

/-- **Existence to the right.** For `0 < a < r₀` and any data `(p, q)` there is a solution on
some `(b, ∞)` with `b < r₀`, value `p` and derivative `q` at `r₀`. -/
theorem abTrunc_solution (ν k : ℝ) {a r₀ : ℝ} (ha : 0 < a) (har : a < r₀) (p q : ℝ) :
    ∃ g : ℝ → ℝ, ∃ b, b < r₀ ∧ g r₀ = p ∧ deriv g r₀ = q ∧
      ∀ t, b < t → DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧
        abRadialKinetic ν g t = k ^ 2 * t ^ 2 * g t := by
  obtain ⟨α, hα0, hα⟩ := abLinear_right_exists (abTruncField ν k a) _
    (abTruncField_lipschitz ν k a ha) (abTruncField_cont ν k a ha)
    (fun t => by simp [abTruncField]) r₀ (p, q)
  set h := 1 / (4 * (((Real.toNNReal (1 + 1 / a + (ν ^ 2 / a ^ 2 + k ^ 2)) : ℝ≥0) : ℝ) + 1))
    with hh
  have hhp : 0 < h := by positivity
  have hb : max (r₀ - h) a < r₀ := max_lt (by linarith) har
  have hlt : ∀ t, max (r₀ - h) a < t → r₀ - h < t := fun t ht =>
    lt_of_le_of_lt (le_max_left _ _) ht
  have h1 : ∀ t, max (r₀ - h) a < t → HasDerivAt (fun t => (α t).1) (α t).2 t := by
    intro t ht
    have := (hα t (hlt t ht)).hasFDerivAt.fst.hasDerivAt
    simpa [abTruncField] using this
  have h2 : ∀ t, max (r₀ - h) a < t →
      HasDerivAt (fun t => (α t).2) (-((α t).2 / t) + (ν ^ 2 / t ^ 2 - k ^ 2) * (α t).1) t := by
    intro t ht
    have hta : max t a = t := max_eq_left (le_of_lt (lt_of_le_of_lt (le_max_right _ _) ht))
    have := (hα t (hlt t ht)).hasFDerivAt.snd.hasDerivAt
    simpa [abTruncField, hta] using this
  refine ⟨fun t => (α t).1, max (r₀ - h) a, hb, by simp [hα0], ?_, fun t ht => ?_⟩
  · rw [(h1 r₀ hb).deriv, hα0]
  · have hEq : deriv (fun t => (α t).1) =ᶠ[𝓝 t] fun t => (α t).2 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using (h1 u hu).deriv
    have hd2 := (h2 t ht).congr_of_eventuallyEq hEq
    refine ⟨(h1 t ht).differentiableAt, hd2.differentiableAt, ?_⟩
    have ht0 : t ≠ 0 := (lt_trans ha (lt_of_le_of_lt (le_max_right _ _) ht)).ne'
    unfold abRadialKinetic
    rw [hd2.deriv, (h1 t ht).deriv]
    field_simp
    ring

/-- Transfer of the solution property along an eventual equality. -/
theorem abSol_congr {f g : ℝ → ℝ} {ν k t : ℝ} (hfg : f =ᶠ[𝓝 t] g)
    (hg : DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧
      abRadialKinetic ν g t = k ^ 2 * t ^ 2 * g t) :
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      abRadialKinetic ν f t = k ^ 2 * t ^ 2 * f t := by
  have h1 := hfg.deriv
  refine ⟨hg.1.congr_of_eventuallyEq hfg, hg.2.1.congr_of_eventuallyEq h1, ?_⟩
  have h2 := hg.2.2
  unfold abRadialKinetic at h2 ⊢
  rw [h1.deriv_eq, hfg.deriv_eq, hfg.eq_of_nhds]
  exact h2

/-- **Gluing two solutions at `r₀`** with the same value and derivative there: the result solves
the channel equation on all of `r > 0` (the second derivatives match by the equation). -/
theorem abSol_glue (ν k : ℝ) {f g : ℝ → ℝ} {T b r₀ : ℝ} (hr₀ : 0 < r₀) (hbr : b < r₀)
    (hrT : r₀ < T)
    (hf : ∀ t, 0 < t → t < T → DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      abRadialKinetic ν f t = k ^ 2 * t ^ 2 * f t)
    (hg : ∀ t, b < t → DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ (deriv g) t ∧
      abRadialKinetic ν g t = k ^ 2 * t ^ 2 * g t)
    (h0 : f r₀ = g r₀) (h1 : deriv f r₀ = deriv g r₀) :
    (∀ t, 0 < t → DifferentiableAt ℝ (fun s => if s ≤ r₀ then f s else g s) t ∧
      DifferentiableAt ℝ (deriv (fun s => if s ≤ r₀ then f s else g s)) t ∧
      abRadialKinetic ν (fun s => if s ≤ r₀ then f s else g s) t =
        k ^ 2 * t ^ 2 * (if t ≤ r₀ then f t else g t)) ∧
    (∀ t, t ≤ r₀ → (if t ≤ r₀ then f t else g t) = f t) := by
  have hL : ∀ t, t < r₀ → (fun s => if s ≤ r₀ then f s else g s) =ᶠ[𝓝 t] f := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with u hu
    simp [le_of_lt (mem_Iio.1 hu)]
  have hR : ∀ t, r₀ < t → (fun s => if s ≤ r₀ then f s else g s) =ᶠ[𝓝 t] g := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [not_le.2 (mem_Ioi.1 hu)]
  obtain ⟨hfd, hfd2, hfR⟩ := hf r₀ hr₀ hrT
  obtain ⟨hgd, hgd2, hgR⟩ := hg r₀ hbr
  have hgd' : HasDerivAt g (deriv f r₀) r₀ := by rw [h1]; exact hgd.hasDerivAt
  have hF1 : HasDerivAt (fun s => if s ≤ r₀ then f s else g s) (deriv f r₀) r₀ :=
    abPiecewise_hasDerivAt hfd.hasDerivAt hgd' h0
  have hdF : deriv (fun s => if s ≤ r₀ then f s else g s) =ᶠ[𝓝 r₀]
      fun s => if s ≤ r₀ then deriv f s else deriv g s := by
    refine Filter.Eventually.of_forall fun u => ?_
    rcases lt_trichotomy u r₀ with hu | hu | hu
    · rw [(hL u hu).deriv_eq]; simp [hu.le]
    · rw [hu, hF1.deriv]; simp
    · rw [(hR u hu).deriv_eq]; simp [not_le.2 hu]
  have hsecond : deriv (deriv g) r₀ = deriv (deriv f) r₀ := by
    unfold abRadialKinetic at hfR hgR
    have hr2 : r₀ ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hr2
    linear_combination hfR - hgR + r₀ * h1 - (ν ^ 2 - k ^ 2 * r₀ ^ 2) * h0
  have hgd2' : HasDerivAt (deriv g) (deriv (deriv f) r₀) r₀ := by
    rw [← hsecond]; exact hgd2.hasDerivAt
  have hF2 := (abPiecewise_hasDerivAt hfd2.hasDerivAt hgd2' h1).congr_of_eventuallyEq hdF
  refine ⟨fun t ht => ?_, fun t ht => by simp [ht]⟩
  rcases lt_trichotomy t r₀ with h | h | h
  · have := abSol_congr (hL t h) (hf t ht (by linarith))
    simpa [h.le] using this
  · rw [h]
    refine ⟨hF1.differentiableAt, hF2.differentiableAt, ?_⟩
    unfold abRadialKinetic at hfR ⊢
    rw [hF2.deriv, hF1.deriv]
    simpa using hfR
  · have := abSol_congr (hR t h) (hg t (by linarith))
    simpa [not_le.2 h] using this
/-! ### Linear combinations, the initial value problem and the global second solution -/

/-- Linear combinations of solutions on `(T, ∞)` are solutions. -/
theorem abSol_comb (ν k a b T : ℝ) {J Y : ℝ → ℝ}
    (hJ : ∀ t, T < t → DifferentiableAt ℝ J t ∧ DifferentiableAt ℝ (deriv J) t ∧
      abRadialKinetic ν J t = k ^ 2 * t ^ 2 * J t)
    (hY : ∀ t, T < t → DifferentiableAt ℝ Y t ∧ DifferentiableAt ℝ (deriv Y) t ∧
      abRadialKinetic ν Y t = k ^ 2 * t ^ 2 * Y t) :
    ∀ t, T < t → DifferentiableAt ℝ (fun s => a * J s + b * Y s) t ∧
      DifferentiableAt ℝ (deriv (fun s => a * J s + b * Y s)) t ∧
      abRadialKinetic ν (fun s => a * J s + b * Y s) t =
        k ^ 2 * t ^ 2 * (a * J t + b * Y t) := by
  intro t ht
  have hd : ∀ u, T < u → HasDerivAt (fun s => a * J s + b * Y s)
      (a * deriv J u + b * deriv Y u) u := fun u hu =>
    (((hJ u hu).1.hasDerivAt).const_mul a).add (((hY u hu).1.hasDerivAt).const_mul b)
  have hEq : deriv (fun s => a * J s + b * Y s) =ᶠ[𝓝 t]
      fun s => a * deriv J s + b * deriv Y s := by
    filter_upwards [Ioi_mem_nhds ht] with u hu using (hd u hu).deriv
  have hd2 : HasDerivAt (fun s => a * deriv J s + b * deriv Y s)
      (a * deriv (deriv J) t + b * deriv (deriv Y) t) t :=
    (((hJ t ht).2.1.hasDerivAt).const_mul a).add (((hY t ht).2.1.hasDerivAt).const_mul b)
  have hd2' := hd2.congr_of_eventuallyEq hEq
  refine ⟨(hd t ht).differentiableAt, hd2'.differentiableAt, ?_⟩
  have h1 := (hJ t ht).2.2
  have h2 := (hY t ht).2.2
  unfold abRadialKinetic at h1 h2 ⊢
  rw [hd2'.deriv, (hd t ht).deriv]
  beta_reduce
  linear_combination a * h1 + b * h2

/-- The reduction-of-order solution has Wronskian `1` with `J_ν(k·)` on `(0, R)`. -/
theorem abSecondSol_wronskian (ν k : ℝ) (hk : 0 < k) {R b : ℝ}
    (hJ : ∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) (hb : 0 < b) (hbR : b < R)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    r * (abBesselSeries ν k r * deriv (abSecondSol ν k b) r -
      deriv (abBesselSeries ν k) r * abSecondSol ν k b r) = 1 := by
  rw [(abSecondSol_solution ν k hk hJ hb hbR r hr hrR).1.deriv]
  unfold abSecondSol
  have hJr := hJ r hr hrR
  field_simp
  ring

/-- **The reduction-of-order solution extends to all of `r > 0`.** It is glued at `b` to the
solution of the truncated system (global existence to the right); the result is a global
solution, equal to `y` on `(0, b]`, with Wronskian `1` with `J_ν(k·)` on all of `r > 0`. -/
theorem abGlobal_Y (ν k : ℝ) (hk : 0 < k) {R b : ℝ}
    (hJ : ∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) (hb : 0 < b) (hbR : b < R) :
    ∃ Y : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
        abRadialKinetic ν Y r = k ^ 2 * r ^ 2 * Y r) ∧
      (∀ r, r ≤ b → Y r = abSecondSol ν k b r) ∧
      (∀ r, 0 < r →
        r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) = 1) := by
  have hsol := abSecondSol_solution ν k hk hJ hb hbR
  obtain ⟨g, c, hc, hg0, hg1, hg⟩ := abTrunc_solution ν k (a := b / 2) (r₀ := b)
    (by linarith) (by linarith) (abSecondSol ν k b b) (deriv (abSecondSol ν k b) b)
  obtain ⟨hY, hYf⟩ := abSol_glue ν k (f := abSecondSol ν k b) (g := g) (T := R) hb hc hbR
    (fun t ht htR => (hsol t ht htR).2) hg hg0.symm hg1.symm
  set Y : ℝ → ℝ := fun s => if s ≤ b then abSecondSol ν k b s else g s with hYdef
  refine ⟨Y, hY, hYf, ?_⟩
  obtain ⟨hDJ, hD2J, hRJ⟩ := abBesselSeries_solution ν k hk
  have hWd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun s => s * (abBesselSeries ν k s * deriv Y s -
      deriv (abBesselSeries ν k) s * Y s)) 0 r := fun r hr =>
    abWronskian_hasDerivAt ν k (ne_of_gt hr) (hY r hr).1 (hY r hr).2.1 (hDJ r hr) (hD2J r hr)
      (hY r hr).2.2 (hRJ r hr)
  intro r hr
  have hb2 : (0 : ℝ) < b / 2 := by linarith
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (hWd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hWd s hs).deriv) (show r ∈ Ioi (0 : ℝ) from hr)
    (show b / 2 ∈ Ioi (0 : ℝ) from hb2)
  have h' : r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) =
      b / 2 * (abBesselSeries ν k (b / 2) * deriv Y (b / 2) -
        deriv (abBesselSeries ν k) (b / 2) * Y (b / 2)) := h
  have hEv : Y =ᶠ[𝓝 (b / 2)] abSecondSol ν k b := by
    filter_upwards [Iio_mem_nhds (show b / 2 < b by linarith)] with u hu
    exact hYf u (le_of_lt hu)
  rw [h', hEv.deriv_eq, hEv.eq_of_nhds]
  exact abSecondSol_wronskian ν k hk hJ hb hbR hb2 (by linarith)

/-- **Initial value problem on `(0, ∞)`.** With a global `Y` of Wronskian `1` with `J`, every
data `(p, q)` at `r₀ > 0` is attained by `a J + b Y`. -/
theorem abGlobal_ivp (ν k : ℝ) (hk : 0 < k) {Y : ℝ → ℝ}
    (hY : ∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
      abRadialKinetic ν Y r = k ^ 2 * r ^ 2 * Y r)
    (hW : ∀ r, 0 < r →
      r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) = 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (p q : ℝ) :
    ∃ a b : ℝ, (∀ r, 0 < r → DifferentiableAt ℝ (fun s => a * abBesselSeries ν k s + b * Y s) r ∧
        DifferentiableAt ℝ (deriv (fun s => a * abBesselSeries ν k s + b * Y s)) r ∧
        abRadialKinetic ν (fun s => a * abBesselSeries ν k s + b * Y s) r =
          k ^ 2 * r ^ 2 * (a * abBesselSeries ν k r + b * Y r)) ∧
      a * abBesselSeries ν k r₀ + b * Y r₀ = p ∧
      deriv (fun s => a * abBesselSeries ν k s + b * Y s) r₀ = q := by
  obtain ⟨hDJ, hD2J, hRJ⟩ := abBesselSeries_solution ν k hk
  have hW₀ := hW r₀ hr₀
  have hD : abBesselSeries ν k r₀ * deriv Y r₀ - deriv (abBesselSeries ν k) r₀ * Y r₀ ≠ 0 := by
    intro h; rw [h, mul_zero] at hW₀; exact zero_ne_one hW₀
  set D := abBesselSeries ν k r₀ * deriv Y r₀ - deriv (abBesselSeries ν k) r₀ * Y r₀ with hDdef
  set a := (p * deriv Y r₀ - q * Y r₀) / D with ha
  set b := (abBesselSeries ν k r₀ * q - deriv (abBesselSeries ν k) r₀ * p) / D with hb
  have hd : HasDerivAt (fun s => a * abBesselSeries ν k s + b * Y s)
      (a * deriv (abBesselSeries ν k) r₀ + b * deriv Y r₀) r₀ :=
    (((hDJ r₀ hr₀).hasDerivAt).const_mul a).add (((hY r₀ hr₀).1.hasDerivAt).const_mul b)
  refine ⟨a, b, abSol_comb ν k _ _ 0 (fun t ht => ⟨hDJ t ht, hD2J t ht, hRJ t ht⟩) hY, ?_, ?_⟩
  · rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD, hDdef]
    ring
  · rw [hd.deriv, ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hD, hDdef]
    ring

/-- **Every solution on `(T, ∞)` (`T ≥ 0`) is `a J + b Y` there**, by the initial value problem
at `T + 1` and uniqueness (`abSol_unique`). -/
theorem abGlobal_rep (ν k : ℝ) (hk : 0 < k) {Y : ℝ → ℝ}
    (hY : ∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
      abRadialKinetic ν Y r = k ^ 2 * r ^ 2 * Y r)
    (hW : ∀ r, 0 < r →
      r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) = 1)
    {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ)
    (hf : ∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ∃ a b : ℝ, ∀ r, T < r → f r = a * abBesselSeries ν k r + b * Y r := by
  have hr₁ : 0 < T + 1 := by linarith
  obtain ⟨a, b, hcomb, h0, h1⟩ := abGlobal_ivp ν k hk hY hW hr₁ (f (T + 1)) (deriv f (T + 1))
  refine ⟨a, b, fun r hr => ?_⟩
  have hm : T < min r (T + 1) := lt_min hr (by linarith)
  have hA : T < (T + min r (T + 1)) / 2 := by linarith
  have hA0 : 0 < (T + min r (T + 1)) / 2 := by linarith
  have hAr : (T + min r (T + 1)) / 2 < r := by linarith [min_le_left r (T + 1)]
  have hA1 : (T + min r (T + 1)) / 2 < T + 1 := by linarith [min_le_right r (T + 1)]
  exact abSol_unique ν k hA0 (f := f) (g := fun s => a * abBesselSeries ν k s + b * Y s)
    (fun t ht => hf t (by linarith)) (fun t ht => hcomb t (by linarith)) hA1 h0.symm h1.symm r hAr

/-! ### Limit point at infinity -/

/-- Antiderivative of `(A cos ks + B sin ks)²`. -/
theorem abTrigSq_hasDerivAt (A B k : ℝ) (hk : 0 < k) (x : ℝ) :
    HasDerivAt (fun s => (A ^ 2 + B ^ 2) / 2 * s +
      ((A ^ 2 - B ^ 2) / 2 * k⁻¹ * (Real.sin (k * s) * Real.cos (k * s)) +
        A * B / 2 * k⁻¹ * (Real.sin (k * s) * Real.sin (k * s) -
          Real.cos (k * s) * Real.cos (k * s))))
      ((A * Real.cos (k * x) + B * Real.sin (k * x)) ^ 2) x := by
  have hs := ((hasDerivAt_id' x).const_mul k).sin
  have hc := ((hasDerivAt_id' x).const_mul k).cos
  have h := ((hasDerivAt_id' x).const_mul ((A ^ 2 + B ^ 2) / 2)).add
    (((hs.mul hc).const_mul ((A ^ 2 - B ^ 2) / 2 * k⁻¹)).add
      (((hs.mul hs).sub (hc.mul hc)).const_mul (A * B / 2 * k⁻¹)))
  convert h using 1
  have hsc := Real.sin_sq_add_cos_sq (k * x)
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  linear_combination (A ^ 2 + B ^ 2) / 2 * hsc -
    ((A ^ 2 - B ^ 2) / 2 * (Real.cos (k * x) ^ 2 - Real.sin (k * x) ^ 2) +
      2 * A * B * Real.sin (k * x) * Real.cos (k * x)) * hkk

theorem abTrigSq_bound (A B k s : ℝ) :
    |(A ^ 2 - B ^ 2) / 2 * k⁻¹ * (Real.sin (k * s) * Real.cos (k * s)) +
      A * B / 2 * k⁻¹ * (Real.sin (k * s) * Real.sin (k * s) -
        Real.cos (k * s) * Real.cos (k * s))| ≤
      |(A ^ 2 - B ^ 2) / 2 * k⁻¹| + |A * B / 2 * k⁻¹| := by
  have hs := Real.abs_sin_le_one (k * s)
  have hc := Real.abs_cos_le_one (k * s)
  have hsc := Real.sin_sq_add_cos_sq (k * s)
  have h1 : |Real.sin (k * s) * Real.cos (k * s)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin (k * s)), abs_nonneg (Real.cos (k * s))]
  have h2 : |Real.sin (k * s) * Real.sin (k * s) - Real.cos (k * s) * Real.cos (k * s)| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_self_nonneg (Real.sin (k * s)),
      mul_self_nonneg (Real.cos (k * s))]
  calc _ ≤ |(A ^ 2 - B ^ 2) / 2 * k⁻¹ * (Real.sin (k * s) * Real.cos (k * s))| +
        |A * B / 2 * k⁻¹ * (Real.sin (k * s) * Real.sin (k * s) -
          Real.cos (k * s) * Real.cos (k * s))| := abs_add_le _ _
    _ = |(A ^ 2 - B ^ 2) / 2 * k⁻¹| * |Real.sin (k * s) * Real.cos (k * s)| +
        |A * B / 2 * k⁻¹| * |Real.sin (k * s) * Real.sin (k * s) -
          Real.cos (k * s) * Real.cos (k * s)| := by
          rw [abs_mul ((A ^ 2 - B ^ 2) / 2 * k⁻¹), abs_mul (A * B / 2 * k⁻¹)]
    _ ≤ |(A ^ 2 - B ^ 2) / 2 * k⁻¹| * 1 + |A * B / 2 * k⁻¹| * 1 := by gcongr
    _ = _ := by ring

/-- **A nonzero solution on `r > 0` is not in `L²((c, ∞), r dr)`** (any real order, `k > 0`,
`c ≥ 1`). By round 4, `√r f = A cos kr + B sin kr + O(1/r)` with `(A, B) ≠ 0`; the square of
the standing wave has mean `(A² + B²)/2`, so its integral over `(c, x)` grows linearly in `x`,
while `r f²` integrable would bound it. -/
theorem abNotIntegrable_infty (ν k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hD : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hD2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hR : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r)
    {r₂ : ℝ} (hr₂ : 0 < r₂) (hf₂ : f r₂ ≠ 0) {c : ℝ} (hc : 1 ≤ c) :
    ¬ IntegrableOn (fun r => r * f r ^ 2) (Ioi c) := by
  intro hI
  obtain ⟨A, B, C, hAB, hz⟩ := ab_radial_asymptotic_amplitude ν k hk f hD hD2 hR
  have hS : 0 < A ^ 2 + B ^ 2 := by
    by_contra hS
    have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    exact hf₂ (hz hA hB r₂ hr₂)
  have hc0 : 0 < c := by linarith
  have hpc : Continuous fun s => (A * Real.cos (k * s) + B * Real.sin (k * s)) ^ 2 := by
    fun_prop
  have hpI : IntegrableOn (fun s => (A * Real.cos (k * s) + B * Real.sin (k * s)) ^ 2)
      (Ioi c) := by
    have hdom : IntegrableOn (fun r => 2 * (r * f r ^ 2) + 2 * C ^ 2 * r ^ (-2 : ℝ)) (Ioi c) :=
      (hI.const_mul 2).add ((integrableOn_Ioi_rpow_of_lt (by norm_num) hc0).const_mul _)
    refine hdom.mono' hpc.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : c < r) => ?_)
    have hr1 : 1 ≤ r := by linarith
    have hr0 : 0 < r := by linarith
    have hb := hAB r hr1
    have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    have hrr : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr0.le, Real.rpow_two]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hrr]
    have h1 : (A * Real.cos (k * r) + B * Real.sin (k * r)) ^ 2 ≤
        2 * (Real.sqrt r * f r) ^ 2 +
          2 * (Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r))) ^ 2 := by
      nlinarith [sq_nonneg (2 * (Real.sqrt r * f r) -
        (A * Real.cos (k * r) + B * Real.sin (k * r)))]
    have h2 : (Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r))) ^ 2 ≤
        (C / r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hg2 : (Real.sqrt r * f r) ^ 2 = r * f r ^ 2 := by rw [mul_pow, hsq]
    have hC : (C / r) ^ 2 = C ^ 2 * (r ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    rw [hg2] at h1
    rw [hC] at h2
    linarith
  have hle : ∀ x, c ≤ x → ∫ s in c..x, (A * Real.cos (k * s) + B * Real.sin (k * s)) ^ 2 ≤
      ∫ s in Ioi c, (A * Real.cos (k * s) + B * Real.sin (k * s)) ^ 2 := by
    intro x hx
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_mono_set hpI (ae_of_all _ fun s => sq_nonneg _)
      (ae_of_all _ fun s hs => Ioc_subset_Ioi_self hs)
  set M := ∫ s in Ioi c, (A * Real.cos (k * s) + B * Real.sin (k * s)) ^ 2
  set E := |(A ^ 2 - B ^ 2) / 2 * k⁻¹| + |A * B / 2 * k⁻¹|
  have hE0 : 0 ≤ E := by positivity
  set x := c + 2 * (|M| + 2 * E + 1) / (A ^ 2 + B ^ 2)
  have hx : c ≤ x := by
    have : 0 ≤ 2 * (|M| + 2 * E + 1) / (A ^ 2 + B ^ 2) := by positivity
    linarith
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => abTrigSq_hasDerivAt A B k hk y) (hpc.intervalIntegrable c x)
  have hbx := abTrigSq_bound A B k x
  have hbc := abTrigSq_bound A B k c
  have hlin : (A ^ 2 + B ^ 2) / 2 * x - (A ^ 2 + B ^ 2) / 2 * c = |M| + 2 * E + 1 := by
    simp only [x]; field_simp; ring
  have := hle x hx
  rw [hFTC] at this
  have hM := le_abs_self M
  rw [abs_le] at hbx hbc
  linarith [hbx.1, hbc.2]

/-! ### The k = 0 power solution -/

theorem abRpow_solution_zero (ν : ℝ) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun x : ℝ => x ^ ν) r ∧
      DifferentiableAt ℝ (deriv fun x : ℝ => x ^ ν) r ∧
      abRadialKinetic ν (fun x : ℝ => x ^ ν) r = 0 := by
  have h1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x ^ ν) (ν * x ^ (ν - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hEq : deriv (fun x : ℝ => x ^ ν) =ᶠ[𝓝 r] fun x => ν * x ^ (ν - 1) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using (h1 x hx).deriv
  have h2 : HasDerivAt (fun x : ℝ => ν * x ^ (ν - 1)) (ν * ((ν - 1) * r ^ (ν - 1 - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul ν
  have h2' := h2.congr_of_eventuallyEq hEq
  refine ⟨(h1 r hr).differentiableAt, h2'.differentiableAt, ?_⟩
  unfold abRadialKinetic
  rw [h2'.deriv, (h1 r hr).deriv, Real.rpow_sub_one hr.ne' (ν - 1),
    Real.rpow_sub_one hr.ne' ν]
  field_simp
  ring
/-! ### Main results -/

/-- Setup shared by the main results: `J_ν(k·)` has no zero on `(0, R)` and the global second
solution `Y` (equal to the reduction-of-order `y` on `(0, R/2]`) has Wronskian `1` with it. -/
theorem abGlobal_setup (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ∃ R c C : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < c ∧ 0 < C ∧
      (∀ r, 0 < r → r < R →
        c * r ^ ν ≤ |abBesselSeries ν k r| ∧ |abBesselSeries ν k r| ≤ C * r ^ ν) ∧
      (∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) ∧
      ∃ Y : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
        abRadialKinetic ν Y r = k ^ 2 * r ^ 2 * Y r) ∧
      (∀ r, r ≤ R / 2 → Y r = abSecondSol ν k (R / 2) r) ∧
      (∀ r, 0 < r →
        r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) = 1) := by
  obtain ⟨R, c, C, hR, hR1, hc, hC, hB, hJ⟩ := abJ_setup ν k hν hk
  exact ⟨R, c, C, hR, hR1, hc, hC, hB, hJ,
    abGlobal_Y ν k hk hJ (by linarith : (0 : ℝ) < R / 2) (by linarith)⟩

/-- **QA-11.10 (proposed). Limit point at `∞` for every channel, `k > 0`.** For every real order
`ν ≥ 0`, `k > 0` and `T ≥ 0`, a solution `f` of the channel equation on `(T, ∞)` lies in
`L²((b, ∞), r dr)` for some `b` if and only if `f = 0` on `(T, ∞)`. So no nonzero solution is
square-integrable near `∞` (Weyl's limit-point case, in its strong form at positive energy). -/
theorem ab_channel_limit_point_infty (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) (T : ℝ) (hT : 0 ≤ T)
    (f : ℝ → ℝ)
    (hf : ∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    (∃ b : ℝ, IntegrableOn (fun r => r * f r ^ 2) (Ioi b)) ↔ ∀ r, T < r → f r = 0 := by
  constructor
  · rintro ⟨b, hI⟩
    obtain ⟨R, c, C, -, -, -, -, -, -, Y, hY, -, hW⟩ := abGlobal_setup ν k hν hk
    obtain ⟨a, b', hrep⟩ := abGlobal_rep ν k hk hY hW hT f hf
    obtain ⟨hDJ, hD2J, hRJ⟩ := abBesselSeries_solution ν k hk
    have hF := abSol_comb ν k a b' 0 (fun t ht => ⟨hDJ t ht, hD2J t ht, hRJ t ht⟩) hY
    by_contra hne
    push Not at hne
    obtain ⟨r₂, hr₂, hf₂⟩ := hne
    have hF₂ : a * abBesselSeries ν k r₂ + b' * Y r₂ ≠ 0 := by rw [← hrep r₂ hr₂]; exact hf₂
    have hc1 : 1 ≤ max (max b T) 1 := le_max_right _ _
    refine abNotIntegrable_infty ν k hk (fun s => a * abBesselSeries ν k s + b' * Y s)
      (fun t ht => (hF t ht).1) (fun t ht => (hF t ht).2.1) (fun t ht => (hF t ht).2.2)
      (by linarith : 0 < r₂) hF₂ hc1 ?_
    refine (hI.mono_set (Ioi_subset_Ioi (le_trans (le_max_left _ _) (le_max_left _ _)))).congr_fun
      (fun r hr => ?_) measurableSet_Ioi
    have hTr : T < r :=
      lt_of_le_of_lt (le_trans (le_max_right b T) (le_max_left _ _)) (mem_Ioi.1 hr)
    simp only [hrep r hTr]
  · intro h0
    refine ⟨T, (integrableOn_zero).congr_fun (fun r hr => ?_) measurableSet_Ioi⟩
    simp [h0 r hr]

/-- **`ab_channel_limit_point_infty_zero_energy` (unnumbered). Limit point at `∞` at zero energy.** At `k = 0` the power `r^ν`
(`ν ≥ 0`; the constant `1` at `ν = 0`) solves the order-`ν` channel equation on `r > 0`, and it
lies in `L²((b, ∞), r dr)` for no `b`. So at `k = 0` not every solution is square-integrable
near `∞` (limit point; unlike `k > 0`, the solution `r^{−ν}`, `ν > 1`, is square-integrable
there). -/
theorem ab_channel_limit_point_infty_zero_energy (ν : ℝ) (hν : 0 ≤ ν) :
    (∀ r, 0 < r → DifferentiableAt ℝ (fun x : ℝ => x ^ ν) r ∧
      DifferentiableAt ℝ (deriv fun x : ℝ => x ^ ν) r ∧
      abRadialKinetic ν (fun x : ℝ => x ^ ν) r = 0 ^ 2 * r ^ 2 * r ^ ν) ∧
    ∀ b : ℝ, ¬ IntegrableOn (fun r : ℝ => r * (r ^ ν) ^ 2) (Ioi b) := by
  refine ⟨fun r hr => ?_, fun b hI => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := abRpow_solution_zero ν hr
    exact ⟨h1, h2, by rw [h3]; ring⟩
  · have hc : 0 < max b 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h' : IntegrableOn (fun r : ℝ => r ^ (1 + 2 * ν)) (Ioi (max b 1)) :=
      (hI.mono_set (Ioi_subset_Ioi (le_max_left b 1))).congr_fun
        (fun r hr => abRpow_sq_mul (lt_trans hc hr) ν) measurableSet_Ioi
    have := (integrableOn_Ioi_rpow_iff hc).1 h'
    linarith

/-- **`ab_channel_global_existence` (unnumbered). Global existence and uniqueness for the channel equation.** For real
`ν ≥ 0` and `k > 0`: every initial value problem `f(r₀) = p`, `f'(r₀) = q` at `r₀ > 0` has a
solution on all of `r > 0`; and two solutions on `(T, ∞)`, `T ≥ 0`, with the same value and
derivative at one point `r₁ > T` agree on `(T, ∞)`. (Existence to the right of the puncture by
gluing Picard–Lindelöf solutions of uniform length; towards the puncture by the reduction-of-order
basis of round 10; uniqueness by Grönwall, Mathlib's `ODE_solution_unique_of_mem_Ioo`.) -/
theorem ab_channel_global_existence (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    (∀ r₀ p q : ℝ, 0 < r₀ → ∃ f : ℝ → ℝ,
      (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) ∧ f r₀ = p ∧ deriv f r₀ = q) ∧
    (∀ T, 0 ≤ T → ∀ f g : ℝ → ℝ,
      (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (∀ r, T < r → DifferentiableAt ℝ g r ∧ DifferentiableAt ℝ (deriv g) r ∧
        abRadialKinetic ν g r = k ^ 2 * r ^ 2 * g r) →
      ∀ r₁, T < r₁ → f r₁ = g r₁ → deriv f r₁ = deriv g r₁ → ∀ r, T < r → f r = g r) := by
  refine ⟨fun r₀ p q hr₀ => ?_, fun T hT f g hf hg r₁ hr₁ h0 h1 r hr => ?_⟩
  · obtain ⟨R, c, C, -, -, -, -, -, -, Y, hY, -, hW⟩ := abGlobal_setup ν k hν hk
    obtain ⟨a, b, hcomb, h0, h1⟩ := abGlobal_ivp ν k hk hY hW hr₀ p q
    exact ⟨_, hcomb, h0, h1⟩
  · have hm : T < min r r₁ := lt_min hr hr₁
    have hA0 : 0 < (T + min r r₁) / 2 := by linarith
    exact abSol_unique ν k hA0 (fun t ht => hf t (by linarith)) (fun t ht => hg t (by linarith))
      (by linarith [min_le_right r r₁]) h0 h1 r (by linarith [min_le_left r r₁])

/-- **`ab_channel_global_second_solution` (unnumbered). A global second solution at every order `ν ≥ 0`, integer orders
included.** For `k > 0` there is a solution `Y` of the order-`ν` channel equation on all of
`r > 0` (no Bessel `Y_ν` used) with Wronskian `r (J_ν Y' − J_ν' Y) = 1` with `J_ν(k·)` on
`r > 0`; near `0⁺`, `|Y| ≍ r^{−ν}` for `ν > 0` and `|Y| ≍ −log r` for `ν = 0`; and every
solution on `(T, ∞)`, `T ≥ 0`, is `a J_ν(k·) + b Y` there. -/
theorem ab_channel_global_second_solution (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ∃ Y : ℝ → ℝ,
      (∀ r, 0 < r → DifferentiableAt ℝ Y r ∧ DifferentiableAt ℝ (deriv Y) r ∧
        abRadialKinetic ν Y r = k ^ 2 * r ^ 2 * Y r) ∧
      (∀ r, 0 < r →
        r * (abBesselSeries ν k r * deriv Y r - deriv (abBesselSeries ν k) r * Y r) = 1) ∧
      (0 < ν → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * r ^ (-ν) ≤ |Y r| ∧ |Y r| ≤ C * r ^ (-ν)) ∧
      (ν = 0 → ∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * (-Real.log r) ≤ |Y r| ∧ |Y r| ≤ C * (-Real.log r)) ∧
      (∀ T, 0 ≤ T → ∀ f : ℝ → ℝ,
        (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
          abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
        ∃ a b : ℝ, ∀ r, T < r → f r = a * abBesselSeries ν k r + b * Y r) := by
  obtain ⟨R, c, C, hR, hR1, hc, hC, hB, hJ, Y, hY, hYy, hW⟩ := abGlobal_setup ν k hν hk
  have hb : (0 : ℝ) < R / 2 := by linarith
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), Y r = abSecondSol ν k (R / 2) r := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb)] with r hr
    exact hYy r (le_of_lt hr)
  refine ⟨Y, hY, hW, fun hpos => ?_, fun h0 => ?_,
    fun T hT f hf => abGlobal_rep ν k hk hY hW hT f hf⟩
  · obtain ⟨c₂, C₂, hc₂, -, hy⟩ :=
      abSecondSol_pos_bounds ν k hpos hk hc hC hB hb (by linarith)
    exact ⟨c₂, C₂, hc₂, by filter_upwards [hy, hev] with r h he; rw [he]; exact h⟩
  · subst h0
    have hB0 : ∀ r, 0 < r → r < R → c * r ^ (0 : ℝ) ≤ |abBesselSeries 0 k r| ∧
        |abBesselSeries 0 k r| ≤ C * r ^ (0 : ℝ) := hB
    obtain ⟨c₂, C₂, hc₂, -, hy⟩ :=
      abSecondSol_zero_bounds k hk hc hC hB0 hb (by linarith) (by linarith)
    exact ⟨c₂, C₂, hc₂, by filter_upwards [hy, hev] with r h he; rw [he]; exact ⟨h.1, h.2.1⟩⟩

/-- **QA-11.11 (proposed). Limit circle at the puncture, global form, every real order
`ν ≥ 0`.** For `k > 0`: every solution of the channel equation on `r > 0` lies in
`L²((0, 1], r dr)` if and only if `ν < 1`. This restates `ab_channel_limit_point_circle_all` without the local
formulation: for `ν ≥ 1` (integer orders included) the global second solution of `ab_channel_global_second_solution` is
not square-integrable near `0`. -/
theorem ab_channel_limit_circle_global (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ ν < 1 := by
  refine ⟨fun hall => ?_, fun h1 => (ab_channel_limit_point_circle_all ν k hν hk).2.1 h1⟩
  by_contra hnot
  have h1 : 1 ≤ ν := not_lt.1 hnot
  obtain ⟨R, c, C, hR, hR1, hc, hC, hB, hJ, Y, hY, hYy, -⟩ := abGlobal_setup ν k hν hk
  have hb : (0 : ℝ) < R / 2 := by linarith
  obtain ⟨c₂, C₂, hc₂, -, hy⟩ :=
    abSecondSol_pos_bounds ν k (by linarith) hk hc hC hB hb (by linarith)
  have hI := hall Y (fun r hr => (hY r hr).1) (fun r hr => (hY r hr).2.1)
    (fun r hr => (hY r hr).2.2)
  refine abNotIntegrableOn_loc (by linarith : 1 + 2 * (-ν) ≤ -1) (pow_pos hc₂ 2) ?_ one_pos hI
  filter_upwards [hy, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)]
    with r hr hr0 hrb
  have hr0' : (0 : ℝ) < r := hr0
  rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _)), hYy r (le_of_lt hrb)]
  exact abMulSq_ge hr0' hc₂.le hr.1

/-- **QA-11.12 (proposed). Weyl classification of each channel.** For real `ν ≥ 0` and `k > 0`,
pointwise (no operator theory): the puncture is limit circle iff `ν < 1` (every solution near
`0` is in `L²(r dr)` near `0`, `ab_channel_limit_point_circle_all`; equivalently every global solution is in
`L²((0, 1], r dr)`, QA-11.11); the endpoint `∞` is limit point (no nonzero solution on
`(T, ∞)` is square-integrable near `∞`, QA-11.10); hence no nonzero solution lies in
`L²((0, ∞), r dr)`. Deficiency indices and self-adjoint extensions are not formalized. -/
theorem ab_channel_weyl_classification (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ((∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ↔ ν < 1) ∧
    ((∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ↔ ν < 1) ∧
    (∀ T, 0 ≤ T → ∀ f : ℝ → ℝ,
      (∀ r, T < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (∃ b : ℝ, IntegrableOn (fun r => r * f r ^ 2) (Ioi b)) → ∀ r, T < r → f r = 0) ∧
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (IntegrableOn (fun r => r * f r ^ 2) (Ioi 0) ↔ ∀ r, 0 < r → f r = 0)) :=
  ⟨(ab_channel_limit_point_circle_all ν k hν hk).1, ab_channel_limit_circle_global ν k hν hk,
    fun T hT f hf => (ab_channel_limit_point_infty ν k hν hk T hT f hf).1,
    fun f hf => ⟨fun hI => (ab_channel_limit_point_infty ν k hν hk 0 le_rfl f hf).1 ⟨0, hI⟩,
      fun h0 => (integrableOn_zero).congr_fun (fun r hr => by simp [h0 r hr]) measurableSet_Ioi⟩⟩

end Coelestis.AdvancedQuantum
