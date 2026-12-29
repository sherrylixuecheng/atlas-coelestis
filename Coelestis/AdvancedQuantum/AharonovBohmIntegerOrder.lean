import Coelestis.AdvancedQuantum.AharonovBohmChannelDomain
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# QA-11 · Aharonov–Bohm channels of integer order: the logarithmic solution and integer flux

At normalized flux `α` the channel `m` has radial operator `τ_ν f = −f'' − f'/r + ν² f/r²` on
`L²((0, ∞), r dr)` with `ν = |m − α|`; `τ_ν f = k² f` is `abRadialKinetic ν f = k² r² f`.
Round 9 (`AharonovBohmChannelDomain`) settled the puncture for non-integer `ν > 0`, using the
second solution `J_{−ν}`. At integer order `J_{−n} = (−1)ⁿ J_n` (DLMF 10.4.1) is not a second
solution, and Mathlib has no `Y_n`. This module builds the second solution by reduction of order
and treats every real order `ν ≥ 0` uniformly; integer orders are the new case.

* **Reduction of order (helpers).** On `(0, R)` where `c r^ν ≤ |J_ν(kr)| ≤ C r^ν` (so `J ≠ 0`),
  `y = J ∫_b^r ds/(s J²)` solves the channel equation (`abSecondSol_solution`); Abel's identity
  makes the Wronskian `r (J f' − J' f)` constant (`abWronskian_hasDerivAt`), so every solution on
  `(0, T)`, `T ≤ R`, is `a J + w y` (`abLocal_rep`); a vanishing Wronskian forces `f = c J` on all
  of `r > 0` through the round-4 asymptotic amplitudes (`abWronskian_zero`).
* **`ab_channel_log_solution` (order 0).** `y` grows like `−log r` (DLMF 10.7.1, 10.8.2 for `Y₀`), is unbounded,
  and `r y²` is integrable near `0`: the order-0 channel is limit circle.
* **`ab_channel_second_solution_pos` (order ν > 0, integer or not).** `y` behaves like `r^{−ν}` (DLMF 10.7.4).
* **`ab_channel_limit_point_circle_all` (every real ν ≥ 0).** Every local solution is square-integrable near `0` iff
  `ν < 1`; for `ν < 1` every solution is in `L²((0,1], r dr)`; for `ν ≥ 1` a solution is in
  `L²((0,1], r dr)` iff it is a multiple of `J_ν(k·)`.
* **QA-11.9 (every real ν ≥ 0).** Bounded on `(0, 1]` iff multiple of `J_ν`; finite energy form
  `∫₀¹ (r f'² + ν² f²/r)` iff multiple of `J_ν` (at `ν = 0` this is `∫ r f'² < ∞`, which excludes
  the logarithmic solution); for `ν > 0` also `f → 0` and `∫ f²/r < ∞`.
* **`ab_integer_flux_limit_circle_channel` (integer flux).** At `α = n ∈ ℤ` the only limit-circle channel is `m = n`.

Limit point / limit circle is stated locally (solutions on `(0, T)`), as in Weyl's definition:
a global second solution at integer order would need `Y_n` or global ODE existence, which is not
available. Not covered: deficiency indices and self-adjoint extensions (Weyl's alternative, the
`L²` operator theory), the endpoint `∞`, the point-interaction extensions of the order-0 channel.

Sources: DLMF §10.2, 10.4.1, 10.7.1/10.7.3/10.7.4, 10.8.1/10.8.2 (read 2026-12-28); D. Fermi,
arXiv:2407.15115, §2 (below Eq. 2.6: `H_α ≅ H_{α−k}`, `k ∈ ℤ`) and §3.1.

Catalogue id: QA-11.9 (proposed); the other results are unnumbered. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set MeasureTheory Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-! ### Abel's identity: the Wronskian `r (g f' − g' f)` is constant -/

/-- For two solutions of the channel equation at `r ≠ 0`, the Wronskian
`s ↦ s (g s f'(s) − g'(s) f(s))` has derivative `0` at `r`. -/
theorem abWronskian_hasDerivAt (ν k : ℝ) {f g : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf : DifferentiableAt ℝ f r) (hf2 : DifferentiableAt ℝ (deriv f) r)
    (hg : DifferentiableAt ℝ g r) (hg2 : DifferentiableAt ℝ (deriv g) r)
    (hRf : abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r)
    (hRg : abRadialKinetic ν g r = k ^ 2 * r ^ 2 * g r) :
    HasDerivAt (fun s => s * (g s * deriv f s - deriv g s * f s)) 0 r := by
  have h := (hasDerivAt_id' r).mul ((hg.hasDerivAt.mul hf2.hasDerivAt).sub
    (hg2.hasDerivAt.mul hf.hasDerivAt))
  convert h using 1
  unfold abRadialKinetic at hRf hRg
  simp only [Pi.mul_apply, Pi.sub_apply]
  apply mul_left_cancel₀ hr
  linear_combination (g r) * hRf - (f r) * hRg

/-- Pointwise identity linking the Wronskian with the asymptotic amplitude functions of round 4. -/
theorem abAmp_det_identity (k x J f J' f' : ℝ) (hx : 0 < x) :
    (Real.sqrt x * J * Real.cos (k * x) - (1 / (2 * Real.sqrt x) * J + Real.sqrt x * J') *
        Real.sin (k * x) / k) *
      (Real.sqrt x * f * Real.sin (k * x) + (1 / (2 * Real.sqrt x) * f + Real.sqrt x * f') *
        Real.cos (k * x) / k) -
    (Real.sqrt x * J * Real.sin (k * x) + (1 / (2 * Real.sqrt x) * J + Real.sqrt x * J') *
        Real.cos (k * x) / k) *
      (Real.sqrt x * f * Real.cos (k * x) - (1 / (2 * Real.sqrt x) * f + Real.sqrt x * f') *
        Real.sin (k * x) / k) =
    x * (J * f' - J' * f) / k := by
  have hq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hsc := Real.sin_sq_add_cos_sq (k * x)
  have e1 : (Real.sqrt x * J * Real.cos (k * x) - (1 / (2 * Real.sqrt x) * J + Real.sqrt x * J') *
        Real.sin (k * x) / k) *
      (Real.sqrt x * f * Real.sin (k * x) + (1 / (2 * Real.sqrt x) * f + Real.sqrt x * f') *
        Real.cos (k * x) / k) -
    (Real.sqrt x * J * Real.sin (k * x) + (1 / (2 * Real.sqrt x) * J + Real.sqrt x * J') *
        Real.cos (k * x) / k) *
      (Real.sqrt x * f * Real.cos (k * x) - (1 / (2 * Real.sqrt x) * f + Real.sqrt x * f') *
        Real.sin (k * x) / k) =
      (Real.sqrt x * Real.sqrt x) * (J * f' - J' * f) *
        (Real.sin (k * x) ^ 2 + Real.cos (k * x) ^ 2) / k := by ring
  rw [e1, hq, hsc, mul_one]

/-- **Vanishing Wronskian forces proportionality (any real order).** If `J` and `f` solve the
channel equation on `r > 0`, `J` is not identically zero, and `r (J f' − J' f) = 0` for all
`r > 0`, then `f = c J` on `r > 0`. Proof: the Wronskian equals `k` times the determinant of the
round-4 amplitude functions, so the limiting amplitude vectors are parallel; the difference
`f − c J` then has zero amplitudes and vanishes (`abAmp_comb_zero`). -/
theorem abWronskian_zero (ν k : ℝ) (hk : 0 < k) {J f : ℝ → ℝ}
    (hDJ : ∀ r, 0 < r → DifferentiableAt ℝ J r)
    (hD2J : ∀ r, 0 < r → DifferentiableAt ℝ (deriv J) r)
    (hRJ : ∀ r, 0 < r → abRadialKinetic ν J r = k ^ 2 * r ^ 2 * J r)
    (hD : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hD2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hR : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hJ₁ : J r₁ ≠ 0)
    (hW : ∀ r, 0 < r → r * (J r * deriv f r - deriv J r * f r) = 0) :
    ∃ c : ℝ, ∀ r, 0 < r → f r = c * J r := by
  have hSJ := abRadial_conj ν k J hDJ hD2J hRJ
  have hSf := abRadial_conj ν k f hD hD2 hR
  obtain ⟨A₁, B₁, ta₁, tb₁⟩ := abAmp_tendsto hk hSJ
  obtain ⟨A₀, B₀, ta₀, tb₀⟩ := abAmp_tendsto hk hSf
  have hdet : A₁ * B₀ - B₁ * A₀ = 0 := by
    have ht := (ta₁.mul tb₀).sub (tb₁.mul ta₀)
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [abAmp_det_identity k x (J x) (f x) (deriv J x) (deriv f x) hx, hW x hx, zero_div]
  have hne : A₁ ^ 2 + B₁ ^ 2 ≠ 0 := by
    intro h0
    have hA : A₁ = 0 := by nlinarith [sq_nonneg A₁, sq_nonneg B₁]
    have hB : B₁ = 0 := by nlinarith [sq_nonneg A₁, sq_nonneg B₁]
    rw [hA] at ta₁; rw [hB] at tb₁
    have h0' := abAmp_zero hk hSJ ta₁ tb₁ r₁ hr₁
    beta_reduce at h0'
    exact hJ₁ ((mul_eq_zero.mp h0').resolve_left (Real.sqrt_pos.mpr hr₁).ne')
  set c := (A₀ * A₁ + B₀ * B₁) / (A₁ ^ 2 + B₁ ^ 2) with hc
  have hcA : c * A₁ = A₀ := by
    rw [hc, div_mul_eq_mul_div, div_eq_iff hne]; linear_combination B₁ * hdet
  have hcB : c * B₁ = B₀ := by
    rw [hc, div_mul_eq_mul_div, div_eq_iff hne]; linear_combination (-A₁) * hdet
  have h := abAmp_comb_zero hk hSf hSJ hSJ ta₀ tb₀ ta₁ tb₁ ta₁ tb₁ (c₀ := 1) (c₁ := -c)
    (c₂ := 0) (by linear_combination -hcA) (by linear_combination -hcB)
  refine ⟨c, fun r hr => ?_⟩
  have hr' := h r hr
  beta_reduce at hr'
  have hq := (Real.sqrt_pos.mpr hr).ne'
  have h2 : Real.sqrt r * (f r - c * J r) = 0 := by linear_combination hr'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hq)

/-! ### The reduction-of-order solution `y = J ∫ ds / (s J²)` -/

/-- The reduction-of-order integral `u(r) = ∫_b^r ds / (s J_ν(ks)²)`. -/
noncomputable def abSecondU (ν k b r : ℝ) : ℝ :=
  ∫ s in b..r, (s * abBesselSeries ν k s ^ 2)⁻¹

/-- The reduction-of-order solution `y(r) = J_ν(kr) u(r)`; it solves the channel equation where
`J_ν(k·)` has no zero between `b` and `r`. -/
noncomputable def abSecondSol (ν k b r : ℝ) : ℝ :=
  abBesselSeries ν k r * abSecondU ν k b r

theorem abSecondU_hasDerivAt (ν k : ℝ) (hk : 0 < k) {R b : ℝ}
    (hJ : ∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) (hb : 0 < b) (hbR : b < R)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (abSecondU ν k b) (r * abBesselSeries ν k r ^ 2)⁻¹ r := by
  obtain ⟨hD, -, -⟩ := abBesselSeries_solution ν k hk
  have hJc : ContinuousOn (abBesselSeries ν k) (Ioo 0 R) := fun s hs =>
    (hD s hs.1).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s => (s * abBesselSeries ν k s ^ 2)⁻¹) (Ioo 0 R) :=
    (continuousOn_id.mul (hJc.pow 2)).inv₀ fun s hs =>
      mul_ne_zero hs.1.ne' (pow_ne_zero 2 (hJ s hs.1 hs.2))
  have hsub : uIcc b r ⊆ Ioo 0 R := ordConnected_Ioo.uIcc_subset ⟨hb, hbR⟩ ⟨hr, hrR⟩
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr, hrR⟩)
    (hc.continuousAt (Ioo_mem_nhds hr hrR))

/-- The reduction-of-order function solves the channel equation on `(0, R)` (wherever `J ≠ 0`),
with derivative `J' u + 1/(r J)`. -/
theorem abSecondSol_solution (ν k : ℝ) (hk : 0 < k) {R b : ℝ}
    (hJ : ∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) (hb : 0 < b) (hbR : b < R) :
    ∀ r, 0 < r → r < R →
      HasDerivAt (abSecondSol ν k b) (deriv (abBesselSeries ν k) r * abSecondU ν k b r +
        (r * abBesselSeries ν k r)⁻¹) r ∧
      DifferentiableAt ℝ (abSecondSol ν k b) r ∧
      DifferentiableAt ℝ (deriv (abSecondSol ν k b)) r ∧
      abRadialKinetic ν (abSecondSol ν k b) r = k ^ 2 * r ^ 2 * abSecondSol ν k b r := by
  obtain ⟨hD, hD2, hRJ⟩ := abBesselSeries_solution ν k hk
  have hy1 : ∀ s, 0 < s → s < R → HasDerivAt (abSecondSol ν k b)
      (deriv (abBesselSeries ν k) s * abSecondU ν k b s + (s * abBesselSeries ν k s)⁻¹) s := by
    intro s hs hsR
    have h := (hD s hs).hasDerivAt.mul (abSecondU_hasDerivAt ν k hk hJ hb hbR hs hsR)
    have hJs := hJ s hs hsR
    have e : deriv (abBesselSeries ν k) s * abSecondU ν k b s + abBesselSeries ν k s *
        (s * abBesselSeries ν k s ^ 2)⁻¹ =
        deriv (abBesselSeries ν k) s * abSecondU ν k b s + (s * abBesselSeries ν k s)⁻¹ := by
      field_simp
    rw [← e]
    exact h
  intro r hr hrR
  have hEq : deriv (abSecondSol ν k b) =ᶠ[𝓝 r] fun s =>
      deriv (abBesselSeries ν k) s * abSecondU ν k b s + (s * abBesselSeries ν k s)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hr hrR] with s hs
    exact (hy1 s hs.1 hs.2).deriv
  have hJr := hJ r hr hrR
  have h1 := (hD2 r hr).hasDerivAt.mul (abSecondU_hasDerivAt ν k hk hJ hb hbR hr hrR)
  have h2 := ((hasDerivAt_id' r).mul (hD r hr).hasDerivAt).inv (mul_ne_zero hr.ne' hJr)
  have hd2' := (h1.add h2).congr_of_eventuallyEq hEq
  refine ⟨hy1 r hr hrR, (hy1 r hr hrR).differentiableAt, hd2'.differentiableAt, ?_⟩
  have hR := hRJ r hr
  unfold abRadialKinetic at hR ⊢
  rw [hd2'.deriv, (hy1 r hr hrR).deriv]
  simp only [Pi.mul_apply]
  unfold abSecondSol
  have e : -r ^ 2 * (deriv (deriv (abBesselSeries ν k)) r * abSecondU ν k b r +
      deriv (abBesselSeries ν k) r * (r * abBesselSeries ν k r ^ 2)⁻¹ +
      -(1 * abBesselSeries ν k r + r * deriv (abBesselSeries ν k) r) /
        (r * abBesselSeries ν k r) ^ 2) -
      r * (deriv (abBesselSeries ν k) r * abSecondU ν k b r + (r * abBesselSeries ν k r)⁻¹) +
      ν ^ 2 * (abBesselSeries ν k r * abSecondU ν k b r) =
      abSecondU ν k b r * (-r ^ 2 * deriv (deriv (abBesselSeries ν k)) r -
        r * deriv (abBesselSeries ν k) r + ν ^ 2 * abBesselSeries ν k r) := by
    field_simp
    ring
  rw [e, hR]
  ring

/-- **Reduction of order.** On an interval `(0, T)` where `J_ν(k·)` has no zero, every solution
is `a J + w y` with `w` its (constant) Wronskian with `J`. -/
theorem abLocal_rep (ν k : ℝ) (hk : 0 < k) {R b T : ℝ}
    (hJ : ∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) (hb : 0 < b) (hbR : b < R)
    (hTR : T ≤ R) (f : ℝ → ℝ)
    (hf : ∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
      abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ∃ a w : ℝ, (∀ r, 0 < r → r < T →
        r * (abBesselSeries ν k r * deriv f r - deriv (abBesselSeries ν k) r * f r) = w) ∧
      ∀ r, 0 < r → r < T → f r = a * abBesselSeries ν k r + w * abSecondSol ν k b r := by
  obtain ⟨hD, hD2, hRJ⟩ := abBesselSeries_solution ν k hk
  have hWd : ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s => s * (abBesselSeries ν k s * deriv f s -
      deriv (abBesselSeries ν k) s * f s)) 0 r := fun r hr =>
    abWronskian_hasDerivAt ν k hr.1.ne' (hf r hr.1 hr.2).1 (hf r hr.1 hr.2).2.1 (hD r hr.1)
      (hD2 r hr.1) (hf r hr.1 hr.2).2.2 (hRJ r hr.1)
  obtain ⟨w, hw⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hWd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hWd r hr).deriv)
  have hh : ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt
      (fun s => f s / abBesselSeries ν k s - w * abSecondU ν k b s) 0 r := by
    intro r hr
    have hrR := lt_of_lt_of_le hr.2 hTR
    have hJr := hJ r hr.1 hrR
    have h := ((hf r hr.1 hr.2).1.hasDerivAt.div (hD r hr.1).hasDerivAt hJr).sub
      ((abSecondU_hasDerivAt ν k hk hJ hb hbR hr.1 hrR).const_mul w)
    convert h using 1
    have hwr : r * (abBesselSeries ν k r * deriv f r - deriv (abBesselSeries ν k) r * f r) = w :=
      hw r hr
    rw [← hwr]
    have hr0 := hr.1.ne'
    field_simp
    ring
  obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (hh r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hh r hr).deriv)
  refine ⟨a, w, fun r hr hrT => (hw r ⟨hr, hrT⟩ :), fun r hr hrT => ?_⟩
  have h : f r / abBesselSeries ν k r - w * abSecondU ν k b r = a := ha r ⟨hr, hrT⟩
  have hJr := hJ r hr (lt_of_lt_of_le hrT hTR)
  have e1 : f r / abBesselSeries ν k r = a + w * abSecondU ν k b r := by linarith
  have e2 : f r = f r / abBesselSeries ν k r * abBesselSeries ν k r :=
    (div_mul_cancel₀ _ hJr).symm
  rw [e2, e1]
  unfold abSecondSol
  ring

/-! ### Bounds near the puncture -/

/-- For every real `ν ≥ 0` and `k > 0` there is `R ∈ (0, 1]` with `c r^ν ≤ |J_ν(kr)| ≤ C r^ν`
on `(0, R)`, `c, C > 0`; in particular `J_ν(k·)` has no zero there. -/
theorem abJ_setup (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ∃ R c C : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < c ∧ 0 < C ∧
      (∀ r, 0 < r → r < R →
        c * r ^ ν ≤ |abBesselSeries ν k r| ∧ |abBesselSeries ν k r| ≤ C * r ^ ν) ∧
      (∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) := by
  have hΓ : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  obtain ⟨c, C, hc, h⟩ := abBesselSeries_near_zero ν k hk hΓ
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hu0 : (0 : ℝ) < u := hu
  have hR0 : 0 < min u 1 := lt_min hu0 one_pos
  have hB : ∀ r, 0 < r → r < min u 1 →
      c * r ^ ν ≤ |abBesselSeries ν k r| ∧ |abBesselSeries ν k r| ≤ C * r ^ ν :=
    fun r hr hrR => hsub ⟨hr, lt_of_lt_of_le hrR (min_le_left _ _)⟩
  have hm := hB (min u 1 / 2) (by linarith) (by linarith)
  have hp : 0 < (min u 1 / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) ν
  have hcC : c ≤ C := le_of_mul_le_mul_right (hm.1.trans hm.2) hp
  refine ⟨min u 1, c, C, hR0, min_le_right _ _, hc, lt_of_lt_of_le hc hcC, hB,
    fun r hr hrR => ?_⟩
  have h1 := (hB r hr hrR).1
  have : 0 < c * r ^ ν := mul_pos hc (Real.rpow_pos_of_pos hr ν)
  exact abs_pos.mp (lt_of_lt_of_le this h1)

/-- Two-sided bound on the reduction-of-order integral by the power integral. -/
theorem abSecondU_bounds (ν k : ℝ) (hk : 0 < k) {R b c C : ℝ} (hc : 0 < c)
    (hB : ∀ r, 0 < r → r < R →
      c * r ^ ν ≤ |abBesselSeries ν k r| ∧ |abBesselSeries ν k r| ≤ C * r ^ ν)
    (hbR : b < R) {r : ℝ} (hr : 0 < r) (hrb : r ≤ b) :
    (C ^ 2)⁻¹ * (∫ s in r..b, s ^ (-(1 + 2 * ν))) ≤ -abSecondU ν k b r ∧
      -abSecondU ν k b r ≤ (c ^ 2)⁻¹ * ∫ s in r..b, s ^ (-(1 + 2 * ν)) := by
  obtain ⟨hD, -, -⟩ := abBesselSeries_solution ν k hk
  have hsub : ∀ s ∈ Icc r b, 0 < s ∧ s < R := fun s hs =>
    ⟨lt_of_lt_of_le hr hs.1, lt_of_le_of_lt hs.2 hbR⟩
  have hJc : ContinuousOn (abBesselSeries ν k) (Icc r b) := fun s hs =>
    (hD s (hsub s hs).1).continuousAt.continuousWithinAt
  have hJpos : ∀ s ∈ Icc r b, 0 < s * abBesselSeries ν k s ^ 2 := by
    intro s hs
    obtain ⟨hs0, hsR⟩ := hsub s hs
    have h1 := (hB s hs0 hsR).1
    have h2 : 0 < c * s ^ ν := mul_pos hc (Real.rpow_pos_of_pos hs0 ν)
    have h3 : abBesselSeries ν k s ≠ 0 := abs_pos.mp (lt_of_lt_of_le h2 h1)
    exact mul_pos hs0 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h3)))
  have hgc : ContinuousOn (fun s => (s * abBesselSeries ν k s ^ 2)⁻¹) (Icc r b) :=
    (continuousOn_id.mul (hJc.pow 2)).inv₀ fun s hs => (hJpos s hs).ne'
  have hpc : ContinuousOn (fun s : ℝ => s ^ (-(1 + 2 * ν))) (Icc r b) := fun s hs =>
    (Real.continuousAt_rpow_const s _ (Or.inl (hsub s hs).1.ne')).continuousWithinAt
  have hu : -abSecondU ν k b r = ∫ s in r..b, (s * abBesselSeries ν k s ^ 2)⁻¹ := by
    unfold abSecondU; rw [intervalIntegral.integral_symm, neg_neg]
  rw [hu, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on hrb
      ((continuousOn_const.mul hpc).intervalIntegrable_of_Icc hrb)
      (hgc.intervalIntegrable_of_Icc hrb) fun s hs => ?_
    obtain ⟨hs0, hsR⟩ := hsub s hs
    have h := abMulSq_le hs0 (hB s hs0 hsR).2
    have e : (C ^ 2)⁻¹ * s ^ (-(1 + 2 * ν)) = (C ^ 2 * s ^ (1 + 2 * ν))⁻¹ := by
      rw [mul_inv, Real.rpow_neg hs0.le]
    rw [e]
    exact inv_anti₀ (hJpos s hs) h
  · refine intervalIntegral.integral_mono_on hrb (hgc.intervalIntegrable_of_Icc hrb)
      ((continuousOn_const.mul hpc).intervalIntegrable_of_Icc hrb) fun s hs => ?_
    obtain ⟨hs0, hsR⟩ := hsub s hs
    have h := abMulSq_ge hs0 hc.le (hB s hs0 hsR).1
    have e : (c ^ 2)⁻¹ * s ^ (-(1 + 2 * ν)) = (c ^ 2 * s ^ (1 + 2 * ν))⁻¹ := by
      rw [mul_inv, Real.rpow_neg hs0.le]
    rw [e]
    exact inv_anti₀ (by have := Real.rpow_pos_of_pos hs0 (1 + 2 * ν); positivity) h

theorem abRpow_integral_pos {ν r b : ℝ} (hν : 0 < ν) (hr : 0 < r) (hrb : r ≤ b) :
    ∫ s in r..b, s ^ (-(1 + 2 * ν)) = (r ^ (-(2 * ν)) - b ^ (-(2 * ν))) / (2 * ν) := by
  have h0 : (0 : ℝ) ∉ uIcc r b := by
    rw [Set.uIcc_of_le hrb]; exact fun h => by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨fun h => by linarith, h0⟩),
    show -(1 + 2 * ν) + 1 = -(2 * ν) by ring]
  have h2 : (2 * ν) ≠ 0 := by positivity
  field_simp
  ring

theorem abRpow_integral_zero {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∫ s in r..b, s ^ (-(1 + 2 * (0 : ℝ))) = Real.log (b / r) := by
  have e : (fun s : ℝ => s ^ (-(1 + 2 * (0 : ℝ)))) = fun s => s⁻¹ := by
    funext s; rw [show -(1 + 2 * (0 : ℝ)) = -1 by ring, Real.rpow_neg_one]
  rw [e, integral_inv_of_pos hr hb]

/-- `−log r ≤ 2 r^{−1/2}` for `r > 0`. -/
theorem abNegLog_le {r : ℝ} (hr : 0 < r) : -Real.log r ≤ 2 * r ^ (-(1 / 2 : ℝ)) := by
  have h := Real.log_le_rpow_div (inv_pos.mpr hr).le (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h
  linarith

/-- **Order `ν > 0`.** The reduction-of-order solution behaves like `r^{−ν}`:
`c₂ r^{−ν} ≤ |y| ≤ C₂ r^{−ν}` near `0⁺`. -/
theorem abSecondSol_pos_bounds (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) {R b c C : ℝ} (hc : 0 < c)
    (hC : 0 < C)
    (hB : ∀ r, 0 < r → r < R →
      c * r ^ ν ≤ |abBesselSeries ν k r| ∧ |abBesselSeries ν k r| ≤ C * r ^ ν)
    (hb : 0 < b) (hbR : b < R) :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c₂ * r ^ (-ν) ≤ |abSecondSol ν k b r| ∧ |abSecondSol ν k b r| ≤ C₂ * r ^ (-ν) := by
  refine ⟨c * (C ^ 2)⁻¹ / (4 * ν), C * (c ^ 2)⁻¹ / (2 * ν), by positivity, by positivity, ?_⟩
  have hbp : 0 < b ^ (2 * ν) / 2 := by have := Real.rpow_pos_of_pos hb (2 * ν); positivity
  filter_upwards [abRpow_near_zero (by linarith : 0 < 2 * ν) _ hbp,
    nhdsWithin_le_nhds (Iio_mem_nhds hb)] with r hrA hrb
  obtain ⟨hr0, hrε, -⟩ := hrA
  have hrb' : r ≤ b := le_of_lt hrb
  obtain ⟨hlo, hhi⟩ := abSecondU_bounds ν k hk hc hB hbR hr0 hrb'
  rw [abRpow_integral_pos hν hr0 hrb'] at hlo hhi
  obtain ⟨hJlo, hJhi⟩ := hB r hr0 (lt_trans hrb hbR)
  have hX : 0 < r ^ ν := Real.rpow_pos_of_pos hr0 ν
  have hr2 : 0 < r ^ (2 * ν) := Real.rpow_pos_of_pos hr0 _
  have hb2 : 0 < b ^ (2 * ν) := Real.rpow_pos_of_pos hb _
  have hP : r ^ (-(2 * ν)) = (r ^ (2 * ν))⁻¹ := Real.rpow_neg hr0.le _
  have hQ : b ^ (-(2 * ν)) = (b ^ (2 * ν))⁻¹ := Real.rpow_neg hb.le _
  have hXP : r ^ ν * r ^ (-(2 * ν)) = r ^ (-ν) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hQP : b ^ (-(2 * ν)) ≤ r ^ (-(2 * ν)) / 2 := by
    rw [hP, hQ]
    have h2 : 2 * r ^ (2 * ν) ≤ b ^ (2 * ν) := by linarith
    have := inv_anti₀ (by positivity) h2
    rw [mul_inv] at this
    linarith
  have hQ0 : 0 ≤ b ^ (-(2 * ν)) := by rw [hQ]; positivity
  have hP0 : 0 < r ^ (-(2 * ν)) := by rw [hP]; positivity
  have hI0 : 0 ≤ -abSecondU ν k b r := by
    refine le_trans ?_ hlo
    apply mul_nonneg (by positivity)
    apply div_nonneg (by linarith) (by linarith)
  have hy : |abSecondSol ν k b r| = |abBesselSeries ν k r| * (-abSecondU ν k b r) := by
    unfold abSecondSol; rw [abs_mul, abs_of_nonpos (show abSecondU ν k b r ≤ 0 by linarith)]
  constructor
  · calc c * (C ^ 2)⁻¹ / (4 * ν) * r ^ (-ν)
        = (c * r ^ ν) * ((C ^ 2)⁻¹ * ((r ^ (-(2 * ν)) / 2) / (2 * ν))) := by
          rw [← hXP]; field_simp; ring
      _ ≤ |abBesselSeries ν k r| * (-abSecondU ν k b r) := by
          refine mul_le_mul hJlo (le_trans ?_ hlo) (by positivity) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) (by linarith)) (by positivity)
      _ = |abSecondSol ν k b r| := hy.symm
  · calc |abSecondSol ν k b r| = |abBesselSeries ν k r| * (-abSecondU ν k b r) := hy
      _ ≤ (C * r ^ ν) * ((c ^ 2)⁻¹ * (r ^ (-(2 * ν)) / (2 * ν))) := by
          refine mul_le_mul hJhi (le_trans hhi ?_) hI0 (mul_nonneg hC.le hX.le)
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith) (by linarith)) (by positivity)
      _ = C * (c ^ 2)⁻¹ / (2 * ν) * r ^ (-ν) := by
          rw [← hXP]; field_simp

/-- **Order `0`.** The reduction-of-order solution grows logarithmically:
`c₂ (−log r) ≤ |y| ≤ C₂ (−log r)` near `0⁺`, and `|u| ≤ (−log r)/c²`. -/
theorem abSecondSol_zero_bounds (k : ℝ) (hk : 0 < k) {R b c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hB : ∀ r, 0 < r → r < R →
      c * r ^ (0 : ℝ) ≤ |abBesselSeries 0 k r| ∧ |abBesselSeries 0 k r| ≤ C * r ^ (0 : ℝ))
    (hb : 0 < b) (hb1 : b < 1) (hbR : b < R) :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c₂ * (-Real.log r) ≤ |abSecondSol 0 k b r| ∧ |abSecondSol 0 k b r| ≤ C₂ * (-Real.log r) ∧
      |abSecondU 0 k b r| ≤ (c ^ 2)⁻¹ * (-Real.log r) := by
  refine ⟨c * (C ^ 2)⁻¹ / 2, C * (c ^ 2)⁻¹, by positivity, by positivity, ?_⟩
  have hb2 : 0 < b ^ 2 := by positivity
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb2)] with r hr0 hrb2
  have hr0' : (0 : ℝ) < r := hr0
  have hbb : b ^ 2 < b := by nlinarith
  have hrb : r < b := lt_trans hrb2 hbb
  obtain ⟨hlo, hhi⟩ := abSecondU_bounds 0 k hk hc hB hbR hr0' hrb.le
  rw [abRpow_integral_zero hr0' hb] at hlo hhi
  obtain ⟨hJlo, hJhi⟩ := hB r hr0' (lt_trans hrb hbR)
  rw [Real.rpow_zero, mul_one] at hJlo hJhi
  have hL : Real.log (b / r) = Real.log b - Real.log r := Real.log_div hb.ne' hr0'.ne'
  have hlb : Real.log b < 0 := Real.log_neg hb hb1
  have hlr : Real.log r < 2 * Real.log b := by
    have := Real.log_lt_log hr0' (show r < b ^ 2 from hrb2)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hL1 : Real.log (b / r) ≤ -Real.log r := by rw [hL]; linarith
  have hL2 : -Real.log r / 2 ≤ Real.log (b / r) := by rw [hL]; linarith
  have hL0 : 0 ≤ Real.log (b / r) := by linarith
  have hI0 : 0 ≤ -abSecondU 0 k b r := le_trans (by positivity) hlo
  have hy : |abSecondSol 0 k b r| = |abBesselSeries 0 k r| * (-abSecondU 0 k b r) := by
    unfold abSecondSol; rw [abs_mul, abs_of_nonpos (show abSecondU 0 k b r ≤ 0 by linarith)]
  have hlr0 : 0 ≤ -Real.log r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hy]
    calc c * (C ^ 2)⁻¹ / 2 * (-Real.log r) = c * ((C ^ 2)⁻¹ * (-Real.log r / 2)) := by ring
      _ ≤ |abBesselSeries 0 k r| * (-abSecondU 0 k b r) :=
          mul_le_mul hJlo (le_trans (mul_le_mul_of_nonneg_left hL2 (by positivity)) hlo)
            (mul_nonneg (by positivity) (by linarith)) (abs_nonneg _)
  · rw [hy]
    calc |abBesselSeries 0 k r| * (-abSecondU 0 k b r)
        ≤ C * ((c ^ 2)⁻¹ * (-Real.log r)) :=
          mul_le_mul hJhi (le_trans hhi (mul_le_mul_of_nonneg_left hL1 (by positivity))) hI0
            hC.le
      _ = C * (c ^ 2)⁻¹ * (-Real.log r) := by ring
  · rw [abs_of_nonpos (by linarith)]
    exact le_trans hhi (mul_le_mul_of_nonneg_left hL1 (by positivity))

/-- At order `0` the derivative of `J₀(k·)` is bounded on `(0, 1]`. -/
theorem abBesselSeries_zero_deriv_bound (k : ℝ) (hk : 0 < k) :
    ∃ D : ℝ, ∀ r, 0 < r → r ≤ 1 → |deriv (abBesselSeries 0 k) r| ≤ D := by
  obtain ⟨G, hG, -, hfac⟩ := abBesselSeries_factor 0 k hk
  have hG'c : Continuous (deriv G) := continuousOn_univ.1 hG.deriv.continuousOn
  have hg'c : Continuous fun s : ℝ => (deriv G s).re :=
    Complex.continuous_re.comp (hG'c.comp Complex.continuous_ofReal)
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'c.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨M', fun r hr hr1 => ?_⟩
  have hgd : HasDerivAt (fun s : ℝ => (G s).re) (deriv G r).re r :=
    (hG r (mem_univ _)).differentiableAt.hasDerivAt.real_of_complex
  have hEq : abBesselSeries 0 k =ᶠ[𝓝 r] fun s => (G s).re := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [hfac s hs, Real.rpow_zero, one_mul]
  rw [(hgd.congr_of_eventuallyEq hEq).deriv]
  exact hM' r ⟨hr.le, hr1⟩

/-- Integrability near `0` from a power bound, for a function continuous on `(0, T)`. -/
theorem abIntegrableOn_loc {F : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hF : ContinuousOn F (Ioo 0 T))
    {s K : ℝ} (hs : -1 < s) (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), |F r| ≤ K * r ^ s) :
    ∃ ε, 0 < ε ∧ IntegrableOn F (Ioc 0 ε) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
  have hu0 : (0 : ℝ) < u := hu
  have hd0 : 0 < min (u / 2) (T / 2) := lt_min (by linarith) (by linarith)
  refine ⟨min (u / 2) (T / 2), hd0, ?_⟩
  have hdu : min (u / 2) (T / 2) < u := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdT : min (u / 2) (T / 2) < T := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hR : IntegrableOn (fun r : ℝ => K * r ^ s) (Ioc 0 (min (u / 2) (T / 2))) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hd0).2 hs).const_mul K
  refine hR.mono' ((hF.mono fun r (hr : r ∈ Ioc 0 (min (u / 2) (T / 2))) =>
    ⟨hr.1, lt_of_le_of_lt hr.2 hdT⟩).aestronglyMeasurable measurableSet_Ioc) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun r (hr : r ∈ Ioc 0 (min (u / 2) (T / 2))) => ?_)
  rw [Real.norm_eq_abs]
  exact hsub ⟨hr.1, lt_of_le_of_lt hr.2 hdu⟩

/-- Non-integrability on every `(0, ε]` from a lower power bound with exponent `≤ −1`. -/
theorem abNotIntegrableOn_loc {F : ℝ → ℝ} {s c : ℝ} (hs : s ≤ -1) (hc : 0 < c)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ s ≤ |F r|) {ε : ℝ} (hε : 0 < ε) :
    ¬ IntegrableOn F (Ioc 0 ε) := by
  intro hI
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb
  have hu0 : (0 : ℝ) < u := hu
  have hd0 : 0 < min u ε := lt_min hu0 hε
  have hI' : IntegrableOn F (Ioo 0 (min u ε)) :=
    hI.mono_set fun r hr => ⟨hr.1, hr.2.le.trans (min_le_right _ _)⟩
  have hcont : ContinuousOn (fun r : ℝ => c * r ^ s) (Ioo 0 (min u ε)) := fun r hr =>
    (continuousAt_const.mul (Real.continuousAt_rpow_const r s (Or.inl hr.1.ne'))).continuousWithinAt
  have h2 : IntegrableOn (fun r : ℝ => c * r ^ s) (Ioo 0 (min u ε)) := by
    refine hI'.norm.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun r (hr : r ∈ Ioo 0 (min u ε)) => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by have := hr.1; positivity)]
    exact hsub ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
  have h3 : IntegrableOn (fun r : ℝ => r ^ s) (Ioo 0 (min u ε)) :=
    IntegrableOn.congr_fun (Integrable.const_mul h2 c⁻¹) (fun r _ => by field_simp)
      measurableSet_Ioo
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hd0).1 h3
  linarith

/-- A function continuous on `r > 0` and bounded on `(0, R)` is bounded on `(0, 1]`. -/
theorem abBounded_of_near {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ r, 0 < r → r < R → |f r| ≤ M) : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C := by
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.mono fun r (hr : r ∈ Icc (R / 2) 1) => (by linarith [hr.1] : (0 : ℝ) < r))
  refine ⟨max M M', fun r hr hr1 => ?_⟩
  rcases lt_or_ge r R with h | h
  · exact le_trans (hM r hr h) (le_max_left _ _)
  · exact le_trans (hM' r ⟨by linarith, hr1⟩) (le_max_right _ _)

end Coelestis.AdvancedQuantum

namespace Coelestis.AdvancedQuantum

/-- Eventual form of a local representation on `(0, R)`. -/
theorem abRep_eventually {f g : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : ∀ r, 0 < r → r < R → f r = g r) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = g r := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hrR
  exact h r hr hrR

/-- **`ab_channel_log_solution` (unnumbered). Order `0`: the logarithmic second solution; the channel is limit
circle.** For `k > 0` there are `R > 0` and a solution `y` of the order-`0` channel equation on
`(0, R)` (reduction of order, `y = J₀(k·) ∫ ds/(s J₀(ks)²)`, no Bessel `Y₀` used) such that:
`c (−log r) ≤ |y r| ≤ C (−log r)` near `0⁺` with `c > 0` (logarithmic growth); `|y| → ∞` at `0⁺`
(unbounded); `r y²` is integrable near `0` (so `y ∈ L²(r dr)` near the puncture); and every
solution on `(0, T)`, `T ≤ R`, is `a J₀(k·) + b y`. -/
theorem ab_channel_log_solution (k : ℝ) (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ ∃ y : ℝ → ℝ,
      (∀ r, 0 < r → r < R → DifferentiableAt ℝ y r ∧ DifferentiableAt ℝ (deriv y) r ∧
        abRadialKinetic 0 y r = k ^ 2 * r ^ 2 * y r) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * (-Real.log r) ≤ |y r| ∧ |y r| ≤ C * (-Real.log r)) ∧
      Tendsto (fun r => |y r|) (𝓝[>] 0) atTop ∧
      (∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * y r ^ 2) (Ioc 0 ε)) ∧
      (∀ T, 0 < T → T ≤ R → ∀ f : ℝ → ℝ,
        (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
          abRadialKinetic 0 f r = k ^ 2 * r ^ 2 * f r) →
        ∃ a b : ℝ, ∀ r, 0 < r → r < T → f r = a * abBesselSeries 0 k r + b * y r) := by
  obtain ⟨R, c, C, hR, hR1, hc, hC, hB, hJ⟩ := abJ_setup 0 k le_rfl hk
  have hb : 0 < R / 2 := by linarith
  have hbR : R / 2 < R := by linarith
  have hb1 : R / 2 < 1 := by linarith
  have hsol := abSecondSol_solution 0 k hk hJ hb hbR
  obtain ⟨c₂, C₂, hc₂, hC₂, hy⟩ := abSecondSol_zero_bounds k hk hc hC hB hb hb1 hbR
  have hlog : Tendsto (fun r => -Real.log r) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨R, hR, abSecondSol 0 k (R / 2), fun r hr hrR => (hsol r hr hrR).2,
    ⟨c₂, C₂, hc₂, hy.mono fun r h => ⟨h.1, h.2.1⟩⟩, ?_, ?_, fun T _ hTR f hf => ?_⟩
  · exact tendsto_atTop_mono' _ (hy.mono fun r h => h.1) (hlog.const_mul_atTop hc₂)
  · have hyc : ContinuousOn (fun r => r * abSecondSol 0 k (R / 2) r ^ 2) (Ioo 0 R) :=
      continuousOn_id.mul (ContinuousOn.pow (show ContinuousOn (abSecondSol 0 k (R / 2)) (Ioo 0 R)
        from fun r hr => (hsol r hr.1 hr.2).2.1.continuousAt.continuousWithinAt) 2)
    refine abIntegrableOn_loc hR hyc (by norm_num : (-1 : ℝ) < 1 + 2 * (-(1 / 2 : ℝ)))
      (K := (2 * C₂) ^ 2) ?_
    filter_upwards [hy, self_mem_nhdsWithin] with r h hr0
    have hr0' : (0 : ℝ) < r := hr0
    have hb' : |abSecondSol 0 k (R / 2) r| ≤ 2 * C₂ * r ^ (-(1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (abNegLog_le hr0') hC₂.le
      linarith [h.2.1]
    rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _))]
    exact abMulSq_le hr0' hb'
  · obtain ⟨a, w, -, hrep⟩ := abLocal_rep 0 k hk hJ hb hbR hTR f hf
    exact ⟨a, w, hrep⟩

/-- **`ab_channel_second_solution_pos` (unnumbered). Order `ν > 0` (integer or not): the second solution behaves like
`r^{−ν}`.** For every real `ν > 0` and `k > 0` there are `R > 0` and a solution `y` of the
order-`ν` channel equation on `(0, R)` (reduction of order; no `J_{−ν}` or `Y_ν` used) with
`c r^{−ν} ≤ |y r| ≤ C r^{−ν}` near `0⁺`, `c > 0`, such that every solution on `(0, T)`,
`T ≤ R`, is `a J_ν(k·) + b y`. -/
theorem ab_channel_second_solution_pos (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) :
    ∃ R : ℝ, 0 < R ∧ ∃ y : ℝ → ℝ,
      (∀ r, 0 < r → r < R → DifferentiableAt ℝ y r ∧ DifferentiableAt ℝ (deriv y) r ∧
        abRadialKinetic ν y r = k ^ 2 * r ^ 2 * y r) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ^ (-ν) ≤ |y r| ∧ |y r| ≤ C * r ^ (-ν)) ∧
      (∀ T, 0 < T → T ≤ R → ∀ f : ℝ → ℝ,
        (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
          abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
        ∃ a b : ℝ, ∀ r, 0 < r → r < T → f r = a * abBesselSeries ν k r + b * y r) := by
  obtain ⟨R, c, C, hR, -, hc, hC, hB, hJ⟩ := abJ_setup ν k hν.le hk
  have hb : 0 < R / 2 := by linarith
  have hbR : R / 2 < R := by linarith
  have hsol := abSecondSol_solution ν k hk hJ hb hbR
  obtain ⟨c₂, C₂, hc₂, -, hy⟩ := abSecondSol_pos_bounds ν k hν hk hc hC hB hb hbR
  refine ⟨R, hR, abSecondSol ν k (R / 2), fun r hr hrR => (hsol r hr hrR).2,
    ⟨c₂, C₂, hc₂, hy⟩, fun T _ hTR f hf => ?_⟩
  obtain ⟨a, w, -, hrep⟩ := abLocal_rep ν k hk hJ hb hbR hTR f hf
  exact ⟨a, w, hrep⟩

/-- Global dichotomy: a solution on `r > 0` is either a multiple of `J_ν(k·)` everywhere, or
near the puncture it is `a J + w y` with `w ≠ 0`. -/
theorem abGlobal_dichotomy (ν k : ℝ) (hk : 0 < k) {R b : ℝ}
    (hJ : ∀ r, 0 < r → r < R → abBesselSeries ν k r ≠ 0) (hb : 0 < b) (hbR : b < R)
    (f : ℝ → ℝ) (hD : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hD2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRf : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    (∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∨
    (∃ a w : ℝ, w ≠ 0 ∧ ∀ r, 0 < r → r < R →
      f r = a * abBesselSeries ν k r + w * abSecondSol ν k b r) := by
  obtain ⟨a, w, hW, hrep⟩ := abLocal_rep ν k hk hJ hb hbR le_rfl f
    (fun r hr _ => ⟨hD r hr, hD2 r hr, hRf r hr⟩)
  by_cases hw : w = 0
  · left
    obtain ⟨hDJ, hD2J, hRJ⟩ := abBesselSeries_solution ν k hk
    have hWd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun s => s * (abBesselSeries ν k s * deriv f s -
        deriv (abBesselSeries ν k) s * f s)) 0 r := fun r hr =>
      abWronskian_hasDerivAt ν k (ne_of_gt hr) (hD r hr) (hD2 r hr) (hDJ r hr) (hD2J r hr)
        (hRf r hr) (hRJ r hr)
    have hW0 : ∀ r, 0 < r →
        r * (abBesselSeries ν k r * deriv f r - deriv (abBesselSeries ν k) r * f r) = 0 := by
      intro r hr
      have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs => (hWd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hWd s hs).deriv) (show r ∈ Ioi (0 : ℝ) from hr)
        (show b ∈ Ioi (0 : ℝ) from hb)
      have h' : r * (abBesselSeries ν k r * deriv f r - deriv (abBesselSeries ν k) r * f r) =
          b * (abBesselSeries ν k b * deriv f b - deriv (abBesselSeries ν k) b * f b) := h
      rw [h', hW b hb hbR, hw]
    exact abWronskian_zero ν k hk hDJ hD2J hRJ hD hD2 hRf hb (hJ b hb hbR) hW0
  · exact Or.inr ⟨a, w, hw, hrep⟩

/-- **`ab_channel_limit_point_circle_all` (unnumbered). Limit point / limit circle at the puncture for every real order
`ν ≥ 0`.** For `k > 0`: every solution near the puncture (on any `(0, T)`) is square-integrable
near `0` in `L²(r dr)` if and only if `ν < 1` (limit circle; this includes `ν = 0`, where the
second solution is logarithmic); for `ν < 1` every solution on `r > 0` lies in
`L²((0, 1], r dr)`; and for `ν ≥ 1` (limit point; integer or not) a solution on `r > 0` lies in
`L²((0, 1], r dr)` exactly when it is a multiple of `J_ν(k·)`. -/
theorem ab_channel_limit_point_circle_all (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) :
    ((∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ↔ ν < 1) ∧
    (ν < 1 → ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ∧
    (1 ≤ ν → ∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      (IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1) ↔
        ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r)) := by
  obtain ⟨R, c, C, hR, hR1, hc, hC, hB, hJ⟩ := abJ_setup ν k hν hk
  have hb : 0 < R / 2 := by linarith
  have hbR : R / 2 < R := by linarith
  have hb1 : R / 2 < 1 := by linarith
  have hsol := abSecondSol_solution ν k hk hJ hb hbR
  have hJup : ∀ᶠ r in 𝓝[>] (0 : ℝ), |abBesselSeries ν k r| ≤ C * r ^ ν := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hrR
    exact (hB r hr hrR).2
  -- every local solution is `O(r^t)` with `1 + 2t > −1` when `ν < 1`
  have hupper : ν < 1 → ∀ T, 0 < T → T ≤ R → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) →
      ∃ K t : ℝ, -1 < 1 + 2 * t ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), |f r| ≤ K * r ^ t := by
    intro h1 T hT hTR f hf
    obtain ⟨a, w, -, hrep⟩ := abLocal_rep ν k hk hJ hb hbR hTR f hf
    have hev := abRep_eventually hT hrep
    rcases hν.eq_or_lt with h0 | hpos
    · subst h0
      obtain ⟨c₂, C₂, -, hC₂, hy⟩ := abSecondSol_zero_bounds k hk hc hC hB hb hb1 hbR
      refine ⟨|a| * C + |w| * (2 * C₂), -(1 / 2), by norm_num, ?_⟩
      filter_upwards [hev, hy, hJup, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r he hyr hJr hr0 hr1
      have hr0' : (0 : ℝ) < r := hr0
      have h1 : 1 ≤ r ^ (-(1 / 2 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0' (le_of_lt hr1) (by norm_num)
      have hL := abNegLog_le hr0'
      rw [Real.rpow_zero, mul_one] at hJr
      rw [he]
      calc |a * abBesselSeries 0 k r + w * abSecondSol 0 k (R / 2) r|
          ≤ |a| * |abBesselSeries 0 k r| + |w| * |abSecondSol 0 k (R / 2) r| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |a| * (C * r ^ (-(1 / 2 : ℝ))) + |w| * (2 * C₂ * r ^ (-(1 / 2 : ℝ))) := by
            have e1 : |abBesselSeries 0 k r| ≤ C * r ^ (-(1 / 2 : ℝ)) := by
              calc |abBesselSeries 0 k r| ≤ C := hJr
                _ = C * 1 := (mul_one C).symm
                _ ≤ C * r ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 hC.le
            have e2 : |abSecondSol 0 k (R / 2) r| ≤ 2 * C₂ * r ^ (-(1 / 2 : ℝ)) := by
              have := mul_le_mul_of_nonneg_left hL hC₂.le
              linarith [hyr.2.1]
            exact add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg a))
              (mul_le_mul_of_nonneg_left e2 (abs_nonneg w))
        _ = (|a| * C + |w| * (2 * C₂)) * r ^ (-(1 / 2 : ℝ)) := by ring
    · obtain ⟨c₂, C₂, -, -, hy⟩ := abSecondSol_pos_bounds ν k hpos hk hc hC hB hb hbR
      refine ⟨|a| * |C| + |w| * |C₂|, -ν, by linarith, ?_⟩
      filter_upwards [hev, abComb_upper hpos hJup (hy.mono fun r h => h.2) a w] with r he hr
      rw [he]; exact hr
  have hylow : 1 ≤ ν → ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), c₂ * r ^ (-ν) ≤ |abSecondSol ν k (R / 2) r| := fun h1 => by
    obtain ⟨c₂, C₂, hc₂, -, hy⟩ := abSecondSol_pos_bounds ν k (by linarith) hk hc hC hB hb hbR
    exact ⟨c₂, hc₂, hy.mono fun r h => h.1⟩
  refine ⟨⟨fun hall => ?_, fun h1 T hT f hf => ?_⟩, fun h1 f hD hD2 hRf => ?_,
    fun h1 f hD hD2 hRf => ⟨fun hI => ?_, fun ⟨c', hc'⟩ => ?_⟩⟩
  · -- limit point: the second solution is not square-integrable
    by_contra hnot
    have h1 : 1 ≤ ν := by linarith [not_lt.mp hnot]
    obtain ⟨c₂, hc₂, hyl⟩ := hylow h1
    obtain ⟨ε, hε, hI⟩ := hall R hR (abSecondSol ν k (R / 2)) fun r hr hrR => (hsol r hr hrR).2
    refine abNotIntegrableOn_loc (by linarith : 1 + 2 * (-ν) ≤ -1) (pow_pos hc₂ 2) ?_ hε hI
    filter_upwards [hyl, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _))]
    exact abMulSq_ge hr0' hc₂.le hr
  · -- limit circle: every local solution is square-integrable near `0`
    have hT' : 0 < min T R := lt_min hT hR
    obtain ⟨K, t, ht, hbd⟩ := hupper h1 (min T R) hT' (min_le_right _ _) f
      fun r hr hrT => hf r hr (lt_of_lt_of_le hrT (min_le_left _ _))
    have hfc : ContinuousOn (fun r => r * f r ^ 2) (Ioo 0 T) :=
      continuousOn_id.mul (ContinuousOn.pow (show ContinuousOn f (Ioo 0 T)
        from fun r hr => (hf r hr.1 hr.2).1.continuousAt.continuousWithinAt) 2)
    refine abIntegrableOn_loc hT hfc ht (K := K ^ 2) ?_
    filter_upwards [hbd, self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _))]
    exact abMulSq_le hr0' hr
  · obtain ⟨K, t, ht, hbd⟩ := hupper h1 R hR le_rfl f fun r hr _ => ⟨hD r hr, hD2 r hr, hRf r hr⟩
    exact abSq_integrable (abContinuousOn_of_diff hD) ht hbd
  · rcases abGlobal_dichotomy ν k hk hJ hb hbR f hD hD2 hRf with h | ⟨a, w, hw, hrep⟩
    · exact h
    · exfalso
      have hpos : 0 < ν := by linarith
      obtain ⟨c₂, hc₂, hyl⟩ := hylow h1
      have hlow := abComb_lower hpos hc₂ hJup hyl a w hw
      have hwp := abs_pos.mpr hw
      refine abNotIntegrableOn_loc (by linarith : 1 + 2 * (-ν) ≤ -1)
        (pow_pos (by positivity : 0 < |w| * c₂ / 2) 2) ?_ one_pos hI
      filter_upwards [hlow, abRep_eventually hR hrep, self_mem_nhdsWithin] with r hr he hr0
      have hr0' : (0 : ℝ) < r := hr0
      rw [abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _)), he]
      exact abMulSq_ge hr0' (by positivity) hr
  · refine abSq_integrable (abContinuousOn_of_diff hD) (by linarith) (t := ν)
      (K := |c'| * C) ?_
    filter_upwards [hJup, self_mem_nhdsWithin] with r hr hr0
    rw [hc' r hr0, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg c')

end Coelestis.AdvancedQuantum

namespace Coelestis.AdvancedQuantum

/-- **QA-11.9 (proposed). The bounded / Friedrichs condition selects `J_ν` for every real order
`ν ≥ 0`.** For `k > 0` and a solution `f` of the channel equation on `r > 0`: `f` is bounded on
`(0, 1]` iff it is a multiple of `J_ν(k·)`; the channel energy form
`∫₀¹ (r f'² + ν² f²/r) dr` is finite iff `f` is a multiple of `J_ν(k·)` (at `ν = 0` this is
`∫₀¹ r f'² dr < ∞`, which still excludes the logarithmic solution and selects `J₀`); and for
`ν > 0` also `f → 0` at `0⁺`, and `∫₀¹ f²/r dr < ∞`, are each equivalent to `f` being a
multiple of `J_ν(k·)`. -/
theorem ab_channel_form_domain_all (ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ((∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (IntegrableOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioc 0 1) ↔
      ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
    (0 < ν →
      (Tendsto f (𝓝[>] 0) (𝓝 0) ↔ ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r) ∧
      (IntegrableOn (fun r => f r ^ 2 / r) (Ioc 0 1) ↔
        ∃ c : ℝ, ∀ r, 0 < r → f r = c * abBesselSeries ν k r)) := by
  obtain ⟨R, c, C, hR, hR1, hc, hC, hB, hJ⟩ := abJ_setup ν k hν hk
  have hb : 0 < R / 2 := by linarith
  have hbR : R / 2 < R := by linarith
  have hb1 : R / 2 < 1 := by linarith
  obtain ⟨hDJ, hD2J, hRJ⟩ := abBesselSeries_solution ν k hk
  have hsol := abSecondSol_solution ν k hk hJ hb hbR
  have hdich := abGlobal_dichotomy ν k hk hJ hb hbR f hDiff hDiff2 hRadial
  have hJup : ∀ᶠ r in 𝓝[>] (0 : ℝ), |abBesselSeries ν k r| ≤ C * r ^ ν := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hr hrR
    exact (hB r hr hrR).2
  have hfc : ContinuousOn f (Ioi 0) := abContinuousOn_of_diff hDiff
  have hdc : ContinuousOn (deriv f) (Ioi 0) := fun r hr =>
    (hDiff2 r hr).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioi 0) :=
    (continuousOn_id.mul (hdc.pow 2)).add (continuousOn_const.mul
      ((hfc.pow 2).div continuousOn_id fun r hr => ne_of_gt hr))
  have hf2c : ContinuousOn (fun r => f r ^ 2 / r) (Ioi 0) :=
    (hfc.pow 2).div continuousOn_id fun r hr => ne_of_gt hr
  have hJbdd : ∃ M, ∀ r, 0 < r → r ≤ 1 → |abBesselSeries ν k r| ≤ M :=
    abBounded_of_near (abContinuousOn_of_diff hDJ) hR (M := C) fun r hr hrR =>
      (hB r hr hrR).2.trans (by
        have : r ^ ν ≤ 1 := Real.rpow_le_one hr.le (by linarith) hν
        nlinarith)
  have hJne : ∃ r, 0 < r ∧ abBesselSeries ν k r ≠ 0 := ⟨R / 2, hb, hJ _ hb hbR⟩
  -- multiples of `J` are bounded
  have hmulB : ∀ c' : ℝ, (∀ r, 0 < r → f r = c' * abBesselSeries ν k r) →
      ∃ M, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ M := fun c' hc' => by
    obtain ⟨M, hM⟩ := hJbdd
    exact ⟨|c'| * M, fun r hr hr1 => by
      rw [hc' r hr, abs_mul]; exact mul_le_mul_of_nonneg_left (hM r hr hr1) (abs_nonneg c')⟩
  have hmulDeriv : ∀ c' : ℝ, (∀ r, 0 < r → f r = c' * abBesselSeries ν k r) →
      ∀ r, 0 < r → deriv f r = c' * deriv (abBesselSeries ν k) r := fun c' hc' r hr => by
    have hEq : f =ᶠ[𝓝 r] fun s => c' * abBesselSeries ν k s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hc' s hs
    rw [hEq.deriv_eq, deriv_const_mul c' (hDJ r hr)]
  -- energy for multiples of `J`
  have hmulE : ∀ c' : ℝ, (∀ r, 0 < r → f r = c' * abBesselSeries ν k r) →
      IntegrableOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioc 0 1) := by
    intro c' hc'
    rcases hν.eq_or_lt with h0 | hpos
    · subst h0
      obtain ⟨D, hD⟩ := abBesselSeries_zero_deriv_bound k hk
      refine abIntegrableOn_of_bound hGc (by norm_num : (-1 : ℝ) < 1) (K := (|c'| * D) ^ 2) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
        with r hr0 hr1
      have hr0' : (0 : ℝ) < r := hr0
      have hd := hD r hr0' (le_of_lt hr1)
      rw [hmulDeriv c' hc' r hr0', Real.rpow_one]
      have h1 : |c' * deriv (abBesselSeries 0 k) r| ≤ |c'| * D := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg c')
      have h2 : (c' * deriv (abBesselSeries 0 k) r) ^ 2 ≤ (|c'| * D) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [show (0 : ℝ) ^ 2 * (f r ^ 2 / r) = 0 by ring, add_zero,
        abs_of_nonneg (mul_nonneg hr0'.le (sq_nonneg _))]
      nlinarith
    · obtain ⟨D, hDer⟩ := abBesselSeries_deriv_near_zero ν k hν hk
      refine abIntegrableOn_of_bound hGc (by linarith : -1 < 2 * ν - 1)
        (K := (|c'| * D) ^ 2 + ν ^ 2 * (|c'| * C) ^ 2) ?_
      filter_upwards [hJup, hDer, self_mem_nhdsWithin] with r hr hrd hr0
      have hr0' : (0 : ℝ) < r := hr0
      have hb1' : |f r| ≤ (|c'| * C) * r ^ ν := by
        rw [hc' r hr0', abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg c')
      have hb2' : |r * deriv f r| ≤ (|c'| * D) * r ^ ν := by
        rw [hmulDeriv c' hc' r hr0', show r * (c' * deriv (abBesselSeries ν k) r) =
          c' * (r * deriv (abBesselSeries ν k) r) by ring, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hrd (abs_nonneg c')
      have h1 := abSqDiv_le hr0' hb1'
      have h2 := abSqDiv_le hr0' hb2'
      have e : r * deriv f r ^ 2 = (r * deriv f r) ^ 2 / r := by field_simp
      have h3 : 0 ≤ r * deriv f r ^ 2 := mul_nonneg hr0'.le (sq_nonneg _)
      have h4 : 0 ≤ f r ^ 2 / r := div_nonneg (sq_nonneg _) hr0'.le
      rw [abs_of_nonneg (add_nonneg h3 (mul_nonneg (sq_nonneg ν) h4)), e]
      have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
      nlinarith
  -- the non-regular case, order `0`
  have hcase0 : ν = 0 → ∀ a w : ℝ, w ≠ 0 →
      (∀ r, 0 < r → r < R → f r = a * abBesselSeries ν k r + w * abSecondSol ν k (R / 2) r) →
      (¬ ∃ M, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ M) ∧
      ¬ IntegrableOn (fun r => r * deriv f r ^ 2 + ν ^ 2 * (f r ^ 2 / r)) (Ioc 0 1) := by
    intro h0 a w hw hrep
    subst h0
    obtain ⟨c₂, C₂, hc₂, -, hy⟩ := abSecondSol_zero_bounds k hk hc hC hB hb hb1 hbR
    obtain ⟨D, hD⟩ := abBesselSeries_zero_deriv_bound k hk
    have hwp := abs_pos.mpr hw
    have hlog : Tendsto (fun r => -Real.log r) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hJ0 : ∀ r, 0 < r → r < R →
        c ≤ |abBesselSeries 0 k r| ∧ |abBesselSeries 0 k r| ≤ C := fun r hr hrR => by
      have := hB r hr hrR; rwa [Real.rpow_zero, mul_one, mul_one] at this
    constructor
    · rintro ⟨M, hM⟩
      have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (c₂ * (-Real.log r) ≤ |abSecondSol 0 k (R / 2) r| ∧
          |abSecondSol 0 k (R / 2) r| ≤ C₂ * (-Real.log r) ∧
          |abSecondU 0 k (R / 2) r| ≤ (c ^ 2)⁻¹ * (-Real.log r)) ∧
          (M + |a| * C) / (|w| * c₂) < -Real.log r ∧ 0 < r ∧ r < R ∧ r < 1 := by
        filter_upwards [hy, hlog.eventually (eventually_gt_atTop ((M + |a| * C) / (|w| * c₂))),
          self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR),
          nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨r, hyr, hlr, hr0', hrR, hr1⟩ := hev.exists
      have hfr := hM r hr0' (le_of_lt hr1)
      rw [hrep r hr0' hrR] at hfr
      have hJr := (hJ0 r hr0' hrR).2
      have h1 : |w| * |abSecondSol 0 k (R / 2) r| ≤
          |a * abBesselSeries 0 k r + w * abSecondSol 0 k (R / 2) r| + |a| * C := by
        have := abs_sub_abs_le_abs_sub (w * abSecondSol 0 k (R / 2) r)
          (-(a * abBesselSeries 0 k r))
        rw [abs_mul, abs_neg, abs_mul, sub_neg_eq_add, add_comm] at this
        have := mul_le_mul_of_nonneg_left hJr (abs_nonneg a)
        linarith
      have h2 : |w| * (c₂ * (-Real.log r)) ≤ |w| * |abSecondSol 0 k (R / 2) r| :=
        mul_le_mul_of_nonneg_left hyr.1 hwp.le
      have h3 : M + |a| * C < |w| * c₂ * (-Real.log r) := by
        rw [div_lt_iff₀ (by positivity)] at hlr; linarith
      linarith
    · intro hI
      have hd : ∀ r, 0 < r → r < R → deriv f r = a * deriv (abBesselSeries 0 k) r +
          w * (deriv (abBesselSeries 0 k) r * abSecondU 0 k (R / 2) r +
            (r * abBesselSeries 0 k r)⁻¹) := fun r hr hrR => by
        have hEq : f =ᶠ[𝓝 r] fun s => a * abBesselSeries 0 k s + w * abSecondSol 0 k (R / 2) s := by
          filter_upwards [Ioo_mem_nhds hr hrR] with s hs
          exact hrep s hs.1 hs.2
        exact (((hDJ r hr).hasDerivAt.const_mul a).add
          ((hsol r hr hrR).1.const_mul w)).congr_of_eventuallyEq hEq |>.deriv
      have hC0 : C ≠ 0 := hC.ne'
      set κ := |w| / (2 * C) with hκ
      have hκ0 : 0 < κ := by positivity
      have hφ : Tendsto (fun r : ℝ => |D| * (|a| * r + |w| * (c ^ 2)⁻¹ *
          (-(Real.log r * r ^ (1 : ℝ))))) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have h2 := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
        have h3 := ((h1.const_mul |a|).add ((h2.neg).const_mul (|w| * (c ^ 2)⁻¹))).const_mul |D|
        simpa using h3
      refine abNotIntegrableOn_loc (by norm_num : (2 * (0 : ℝ) - 1) ≤ -1) (pow_pos hκ0 2) ?_
        one_pos hI
      filter_upwards [hy, hφ.eventually (gt_mem_nhds hκ0), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hR)] with r hyr hφr hr0 hrR
      have hr0' : (0 : ℝ) < r := hr0
      have hrR' : r < R := hrR
      have hr1 : r ≤ 1 := by linarith
      obtain ⟨hJlo, hJhi⟩ := hJ0 r hr0' hrR
      have hJne : abBesselSeries 0 k r ≠ 0 := hJ r hr0' hrR
      have hJp : 0 < |abBesselSeries 0 k r| := abs_pos.mpr hJne
      have hDr := hD r hr0' hr1
      -- `r f' = r J' (a + w u) + w / J`
      have hrf : r * deriv f r = r * deriv (abBesselSeries 0 k) r *
          (a + w * abSecondU 0 k (R / 2) r) + w / abBesselSeries 0 k r := by
        rw [hd r hr0' hrR]; field_simp; ring
      have hX : |r * deriv (abBesselSeries 0 k) r * (a + w * abSecondU 0 k (R / 2) r)| ≤
          |D| * (|a| * r + |w| * (c ^ 2)⁻¹ * (-(Real.log r * r ^ (1 : ℝ)))) := by
        rw [Real.rpow_one, abs_mul, abs_mul, abs_of_pos hr0']
        have e1 : |deriv (abBesselSeries 0 k) r| ≤ |D| := hDr.trans (le_abs_self D)
        have e2 : |a + w * abSecondU 0 k (R / 2) r| ≤ |a| + |w| * ((c ^ 2)⁻¹ * (-Real.log r)) := by
          calc |a + w * abSecondU 0 k (R / 2) r| ≤ |a| + |w * abSecondU 0 k (R / 2) r| :=
                abs_add_le _ _
            _ = |a| + |w| * |abSecondU 0 k (R / 2) r| := by rw [abs_mul]
            _ ≤ |a| + |w| * ((c ^ 2)⁻¹ * (-Real.log r)) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hyr.2.2 (abs_nonneg w))
        have e3 : 0 ≤ |a| + |w| * ((c ^ 2)⁻¹ * (-Real.log r)) := le_trans (abs_nonneg _) e2
        calc r * |deriv (abBesselSeries 0 k) r| * |a + w * abSecondU 0 k (R / 2) r|
            ≤ r * |D| * (|a| + |w| * ((c ^ 2)⁻¹ * (-Real.log r))) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hr0'.le) e2 (abs_nonneg _)
              exact mul_nonneg hr0'.le (abs_nonneg _)
          _ = |D| * (|a| * r + |w| * (c ^ 2)⁻¹ * (-(Real.log r * r))) := by ring
      have hW : |w| / C ≤ |w / abBesselSeries 0 k r| := by
        rw [abs_div]; exact div_le_div_of_nonneg_left (abs_nonneg w) hJp hJhi
      have hκr : κ * r ^ (0 : ℝ) ≤ |r * deriv f r| := by
        rw [Real.rpow_zero, mul_one, hrf]
        have hs : r * deriv (abBesselSeries 0 k) r * (a + w * abSecondU 0 k (R / 2) r) +
            w / abBesselSeries 0 k r = w / abBesselSeries 0 k r -
            -(r * deriv (abBesselSeries 0 k) r * (a + w * abSecondU 0 k (R / 2) r)) := by ring
        rw [hs]
        have := abs_sub_abs_le_abs_sub (w / abBesselSeries 0 k r)
          (-(r * deriv (abBesselSeries 0 k) r * (a + w * abSecondU 0 k (R / 2) r)))
        rw [abs_neg] at this
        have hκ2 : κ = |w| / C - |w| / (2 * C) := by rw [hκ]; field_simp; ring
        linarith
      have h1 := abSqDiv_ge hr0' hκ0.le hκr
      have e : r * deriv f r ^ 2 + (0 : ℝ) ^ 2 * (f r ^ 2 / r) = (r * deriv f r) ^ 2 / r := by
        field_simp; ring
      rw [e, abs_of_nonneg (div_nonneg (sq_nonneg _) hr0'.le)]
      exact h1
  -- the non-regular case, order `ν > 0`
  have hlowpos : 0 < ν → ∀ a w : ℝ, w ≠ 0 →
      (∀ r, 0 < r → r < R → f r = a * abBesselSeries ν k r + w * abSecondSol ν k (R / 2) r) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), κ * r ^ (-ν) ≤ |f r| := by
    intro hpos a w hw hrep
    obtain ⟨c₂, C₂, hc₂, -, hy⟩ := abSecondSol_pos_bounds ν k hpos hk hc hC hB hb hbR
    have hwp := abs_pos.mpr hw
    refine ⟨|w| * c₂ / 2, by positivity, ?_⟩
    filter_upwards [abComb_lower hpos hc₂ hJup (hy.mono fun r h => h.1) a w hw,
      abRep_eventually hR hrep] with r hr he
    rw [he]; exact hr
  -- (i) bounded
  have hbdd : (∃ M, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ M) ↔
      ∃ c' : ℝ, ∀ r, 0 < r → f r = c' * abBesselSeries ν k r := by
    refine ⟨fun hM => ?_, fun ⟨c', hc'⟩ => hmulB c' hc'⟩
    rcases hν.eq_or_lt with h0 | hpos
    · rcases hdich with h | ⟨a, w, hw, hrep⟩
      · exact h
      · exact absurd hM (hcase0 h0.symm a w hw hrep).1
    · obtain ⟨M, hM'⟩ := hJbdd
      exact ab_general_order_regular_unique ν k hpos hk _ f hDJ hD2J hRJ ⟨M, hM'⟩ hDiff hDiff2
        hRadial hM hJne
  refine ⟨hbdd, ⟨fun hI => ?_, fun ⟨c', hc'⟩ => hmulE c' hc'⟩, fun hpos => ⟨?_, ?_⟩⟩
  -- (ii) energy
  · rcases hdich with h | ⟨a, w, hw, hrep⟩
    · exact h
    · exfalso
      rcases hν.eq_or_lt with h0 | hpos
      · exact (hcase0 h0.symm a w hw hrep).2 hI
      · obtain ⟨κ, hκ, hlow⟩ := hlowpos hpos a w hw hrep
        refine abNotIntegrableOn_loc (by linarith : 2 * (-ν) - 1 ≤ -1)
          (mul_pos (pow_pos hpos 2) (pow_pos hκ 2)) ?_ one_pos hI
        filter_upwards [hlow, self_mem_nhdsWithin] with r hr hr0
        have hr0' : (0 : ℝ) < r := hr0
        have h1 := abSqDiv_ge hr0' hκ.le hr
        have h2 : 0 ≤ r * deriv f r ^ 2 := mul_nonneg hr0'.le (sq_nonneg _)
        have h3 : 0 ≤ f r ^ 2 / r := div_nonneg (sq_nonneg _) hr0'.le
        rw [abs_of_nonneg (add_nonneg h2 (mul_nonneg (sq_nonneg ν) h3))]
        have h4 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
        nlinarith
  -- (iii) tends to zero (order `ν > 0`)
  · constructor
    · intro hT
      refine hbdd.1 ?_
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
        ((hT.eventually (Metric.ball_mem_nhds 0 one_pos)))
      have hu0 : (0 : ℝ) < u := hu
      refine abBounded_of_near hfc hu0 (M := 1) fun r hr hru => ?_
      have h' : f r ∈ Metric.ball (0 : ℝ) 1 := hsub ⟨hr, hru⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h'
      exact h'.le
    · rintro ⟨c', hc'⟩
      exact (ab_regular_origin_limits ν k hpos f hDiff hDiff2 hRadial (hmulB c' hc')).1
  -- (iv) `∫ f²/r < ∞` (order `ν > 0`)
  · constructor
    · intro hI
      rcases hdich with h | ⟨a, w, hw, hrep⟩
      · exact h
      · exfalso
        obtain ⟨κ, hκ, hlow⟩ := hlowpos hpos a w hw hrep
        refine abNotIntegrableOn_loc (by linarith : 2 * (-ν) - 1 ≤ -1) (pow_pos hκ 2) ?_
          one_pos hI
        filter_upwards [hlow, self_mem_nhdsWithin] with r hr hr0
        have hr0' : (0 : ℝ) < r := hr0
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hr0'.le)]
        exact abSqDiv_ge hr0' hκ.le hr
    · rintro ⟨c', hc'⟩
      refine abIntegrableOn_of_bound hf2c (by linarith : -1 < 2 * ν - 1)
        (K := (|c'| * C) ^ 2) ?_
      filter_upwards [hJup, self_mem_nhdsWithin] with r hr hr0
      have hr0' : (0 : ℝ) < r := hr0
      have hb1' : |f r| ≤ (|c'| * C) * r ^ ν := by
        rw [hc' r hr0', abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg c')
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hr0'.le)]
      exact abSqDiv_le hr0' hb1'

/-- **`ab_integer_flux_limit_circle_channel` (unnumbered). Integer flux: the only limit-circle channel is `m = α`.** At integer
flux `α = n` the channel `m` has integer order `|m − n|`. Every solution near the puncture is
square-integrable near `0` (limit circle) exactly for the channel `m = n` (order `0`, logarithmic
second solution); every other channel (order `|m − n| ≥ 1`) is limit point. -/
theorem ab_integer_flux_limit_circle_channel (n m : ℤ) (k : ℝ) (hk : 0 < k) :
    (∀ T, 0 < T → ∀ f : ℝ → ℝ,
      (∀ r, 0 < r → r < T → DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r ∧
        abRadialKinetic |(m : ℝ) - n| f r = k ^ 2 * r ^ 2 * f r) →
      ∃ ε, 0 < ε ∧ IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 ε)) ↔ m = n := by
  rw [(ab_channel_limit_point_circle_all |(m : ℝ) - n| k (abs_nonneg _) hk).1]
  have e : |(m : ℝ) - n| = ((|m - n| : ℤ) : ℝ) := by rw [Int.cast_abs, Int.cast_sub]
  rw [e, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero]

end Coelestis.AdvancedQuantum
