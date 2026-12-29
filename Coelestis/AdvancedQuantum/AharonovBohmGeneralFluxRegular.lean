import Coelestis.AdvancedQuantum.AharonovBohmHalfFluxRadial

/-!
# QA-11 · Aharonov–Bohm channels at general flux: regular solution and asymptotic phase

At normalized flux `α` the angular channel `m` has cylindrical order `ν = |m − α|`, and the
radial equation is `−r² f'' − r f' + ν² f = k² r² f` on `r > 0` (`abRadialKinetic`). For
non-integer `α` every order is positive, but it is in general not a half-integer, so the
solutions are Bessel functions of real order and are not elementary. This module proves, for
every real order, the two structural facts that make the Aharonov–Bohm partial-wave phase a
property of the channel, without constructing Bessel functions.

* **Asymptotic standing wave (any real `ν`, `k > 0`).** Every solution satisfies
  `√r f(r) = A cos(kr) + B sin(kr) + O(1/r)` on `r ≥ 1`, and `A = B = 0` only for the zero
  solution. Proof: `g = √r f` solves `g'' = ((ν² − 1/4)/r² − k²) g`; the amplitudes
  `a = g cos − g' sin / k`, `b = g sin + g' cos / k` have derivatives `O(|g|/r²)`; the energy
  `E = g² + g'²/k²` obeys `|E'| ≤ (|ν² − 1/4|/k) E / r²`, so `E e^{K/r}` decreases (`E` is bounded)
  and `E e^{−K/r}` increases (so `E → 0` at infinity forces `E ≡ 0`). Monotone brackets
  `a ∓ K'/r` give the limits with an `O(1/r)` error.
* **Regular solutions are unique up to scale (`ν > 0`, any real `ν`).** If `f₁, f₂` are bounded on
  `(0, 1]`, their Wronskian `r (f₁ f₂' − f₁' f₂)` is zero. Proof: it is constant; near the origin
  `ν² − k² r² ≥ ν²/2`, so with `F = r f'` the quantity `h = 2 f F` increases and `(h)' ≥ ν² f²/r`;
  a log-growth argument shows `f → 0`, and the energy `F² − (ν² − k² r²) f²` (increasing,
  nonnegative) shows `F → 0`. Hence the asymptotic amplitudes of `f₁, f₂` are parallel, and
  `f₂ − c f₁` has zero amplitudes, so it vanishes.
* **Flux channels.** For non-integer `α` and every `m`, a nonzero regular solution has a nonzero
  asymptotic standing wave, and every regular solution of the channel is a real multiple of it,
  so its asymptotic phase is determined by `(α, m, k)` alone.

Not covered: the value of the phase (the Bessel asymptotic `cos(kr − νπ/2 − π/4)` of the regular
solution, DLMF 10.17.3, needs a connection formula between the origin and infinity); the existence
of a nonzero regular solution for non-half-integer `ν` (Bessel series); the free channels
`J_{|m|}`; `ν = 0` (integer flux); the operator domain and the planar amplitude.

Catalogue: QA-11.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-! ### Calculus helpers -/

theorem abMonotoneOn_of_hasDerivAt {D : Set ℝ} (hD : Convex ℝ D) {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ D, HasDerivAt φ (φ' x) x) (hpos : ∀ x ∈ interior D, 0 ≤ φ' x) :
    MonotoneOn φ D :=
  monotoneOn_of_deriv_nonneg hD (fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hφ x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hφ x (interior_subset hx)).deriv]; exact hpos x hx)

/-- A function bounded below on `(0, R]` cannot have derivative `≥ c / x` with `c > 0`. -/
theorem abLogGrowth_false {R c B : ℝ} (hR : 0 < R) (hc : 0 < c) {φ φ' : ℝ → ℝ}
    (hφ : ∀ x ∈ Ioc 0 R, HasDerivAt φ (φ' x) x) (hlow : ∀ x ∈ Ioo 0 R, c / x ≤ φ' x)
    (hB : ∀ x ∈ Ioc 0 R, B ≤ φ x) : False := by
  have hmono : MonotoneOn (fun x => φ x - c * Real.log x) (Ioc 0 R) := by
    refine abMonotoneOn_of_hasDerivAt (convex_Ioc 0 R) (φ' := fun x => φ' x - c * x⁻¹)
      (fun x hx => (hφ x hx).sub ((Real.hasDerivAt_log hx.1.ne').const_mul c)) ?_
    intro x hx
    rw [interior_Ioc] at hx
    have h := hlow x hx
    rw [div_eq_mul_inv] at h
    show 0 ≤ φ' x - c * x⁻¹
    linarith
  have hT0 : 0 < (|φ R - B| + 1) / c := by positivity
  set T := (|φ R - B| + 1) / c with hT
  have hx0 : 0 < R * Real.exp (-T) := by positivity
  have hxR : R * Real.exp (-T) ≤ R := by
    have : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc R * Real.exp (-T) ≤ R * 1 := mul_le_mul_of_nonneg_left this hR.le
      _ = R := mul_one R
  have hlog : Real.log (R * Real.exp (-T)) = Real.log R - T := by
    rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hm := hmono ⟨hx0, hxR⟩ ⟨hR, le_rfl⟩ hxR
  simp only at hm
  rw [hlog] at hm
  have hcT : c * T = |φ R - B| + 1 := by rw [hT]; field_simp
  have e1 : c * (Real.log R - T) = c * Real.log R - c * T := by ring
  rw [e1] at hm
  have hBx := hB _ ⟨hx0, hxR⟩
  have habs := le_abs_self (φ R - B)
  linarith

theorem abTendsto_of_mul_self {l : Filter ℝ} {g : ℝ → ℝ}
    (h : Tendsto (fun x => g x * g x) l (𝓝 0)) : Tendsto g l (𝓝 0) := by
  have h2 := h.sqrt
  rw [Real.sqrt_zero] at h2
  have h3 : (fun x => Real.sqrt (g x * g x)) = fun x => |g x| :=
    funext fun x => Real.sqrt_mul_self_eq_abs (g x)
  rw [h3] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero g).2 h2

theorem abTendsto_nhdsGT_zero {q : ℝ → ℝ} (hq0 : ∀ r, 0 < r → 0 ≤ q r)
    (hsmall : ∀ ε, 0 < ε → ∃ r0, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 → q r < ε) :
    Tendsto q (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact lt_of_lt_of_le ha (hq0 r hr)
  · obtain ⟨r0, hr0, h⟩ := hsmall a ha
    filter_upwards [Ioc_mem_nhdsGT hr0] with r hr using h r hr.1 hr.2

theorem abTendsto_of_bound {u : ℝ → ℝ} {A K r0 : ℝ}
    (h : ∀ x, r0 ≤ x → |u x - A| ≤ K / x) : Tendsto u atTop (𝓝 A) := by
  have hK : Tendsto (fun x : ℝ => K / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h0 : Tendsto (fun x => u x - A) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_atTop.2 ⟨r0, fun x hx => by
      rw [Real.norm_eq_abs]; exact h x hx⟩) hK
  have := h0.add_const A
  simpa using this

/-! ### Radial equation: first-order form near the origin -/

theorem abRadial_hasDerivAt_F (ν k : ℝ) {f : ℝ → ℝ}
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x => x * deriv f x) ((ν ^ 2 - k ^ 2 * r ^ 2) * f r / r) r := by
  have hE := hRadial r hr
  unfold abRadialKinetic at hE
  refine ((hasDerivAt_id' r).mul (hDiff2 r hr).hasDerivAt).congr_deriv ?_
  field_simp
  linear_combination -hE

/-- Regular solutions of positive order vanish at the puncture together with `r f'`. -/
theorem ab_regular_origin_limits (ν k : ℝ) (hν : 0 < ν) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) :
    Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun r => r * deriv f r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hBdd
  have hfD : ∀ r, 0 < r → HasDerivAt f (deriv f r) r := fun r hr => (hDiff r hr).hasDerivAt
  have hFD := fun r (hr : 0 < r) => abRadial_hasDerivAt_F ν k hDiff2 hRadial hr
  -- radius where `ν² − k² r² ≥ ν²/2`
  have hR0 : 0 < min 1 (ν / (2 * (|k| + 1))) := lt_min one_pos (by positivity)
  set R := min 1 (ν / (2 * (|k| + 1))) with hRdef
  have hR1 : R ≤ 1 := min_le_left _ _
  have hp : ∀ r, 0 < r → r ≤ R → ν ^ 2 / 2 ≤ ν ^ 2 - k ^ 2 * r ^ 2 := by
    intro r hr hrR
    have h1 : r * (2 * (|k| + 1)) ≤ ν := by
      have := hrR.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have h2 : |k| * r ≤ ν / 2 := by nlinarith [abs_nonneg k]
    have h3 : k ^ 2 * r ^ 2 ≤ (ν / 2) ^ 2 := by
      rw [← sq_abs k, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [sq_nonneg ν]
  have hMsq : ∀ r, 0 < r → r ≤ 1 → f r * f r ≤ M * M := fun r hr hr1 => by
    have := hM r hr hr1
    have h0 := abs_nonneg (f r)
    rw [← abs_mul_abs_self (f r)]
    exact mul_le_mul this this h0 (h0.trans this)
  -- derivatives of `w = f²`, `h = 2 f (r f')` and `e = (r f')² − (ν² − k² r²) f²`
  have hwD : ∀ r, 0 < r → HasDerivAt (fun x => f x * f x)
      (2 * f r * (r * deriv f r) / r) r := fun r hr =>
    ((hfD r hr).mul (hfD r hr)).congr_deriv (by field_simp; ring)
  have hhD : ∀ r, 0 < r → HasDerivAt (fun x => 2 * f x * (x * deriv f x))
      (2 * ((r * deriv f r) * (r * deriv f r) + (ν ^ 2 - k ^ 2 * r ^ 2) * (f r * f r)) / r) r :=
    fun r hr => (((hfD r hr).const_mul 2).mul (hFD r hr)).congr_deriv (by field_simp)
  have hpD : ∀ r : ℝ, HasDerivAt (fun x => ν ^ 2 - k ^ 2 * x ^ 2) (-(k ^ 2 * (2 * r))) r :=
    fun r => by
      have := ((hasDerivAt_pow 2 r).const_mul (k ^ 2)).const_sub (ν ^ 2)
      convert this using 2
      norm_num
  have heD : ∀ r, 0 < r → HasDerivAt
      (fun x => (x * deriv f x) * (x * deriv f x) - (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x))
      (2 * k ^ 2 * r * (f r * f r)) r := fun r hr =>
    (((hFD r hr).mul (hFD r hr)).sub ((hpD r).mul ((hfD r hr).mul (hfD r hr)))).congr_deriv
      (by field_simp; simp only [Pi.mul_apply]; ring)
  -- `h` increases on `(0, R]`
  have hhmono : MonotoneOn (fun x => 2 * f x * (x * deriv f x)) (Ioc 0 R) :=
    abMonotoneOn_of_hasDerivAt (convex_Ioc 0 R) (fun x hx => hhD x hx.1) (fun x hx => by
      rw [interior_Ioc] at hx
      have hp0 : 0 ≤ ν ^ 2 - k ^ 2 * x ^ 2 :=
        le_trans (by positivity) (hp x hx.1 hx.2.le)
      have := mul_nonneg hp0 (mul_self_nonneg (f x))
      exact div_nonneg (by nlinarith [mul_self_nonneg (x * deriv f x)]) hx.1.le)
  -- step 1: `h ≥ 0` on `(0, R]`
  have hh0 : ∀ r, 0 < r → r ≤ R → 0 ≤ 2 * f r * (r * deriv f r) := by
    intro r0 hr0 hr0R
    by_contra hneg
    push Not at hneg
    refine abLogGrowth_false hr0 (neg_pos.mpr hneg) (φ := fun x => -(f x * f x))
      (φ' := fun x => -(2 * f x * (x * deriv f x) / x)) (B := -(M * M))
      (fun x hx => (hwD x hx.1).neg) ?_ ?_
    · intro x hx
      have hmon := hhmono ⟨hx.1, hx.2.le.trans hr0R⟩ ⟨hr0, hr0R⟩ hx.2.le
      simp only at hmon
      show -(2 * f r0 * (r0 * deriv f r0)) / x ≤ -(2 * f x * (x * deriv f x) / x)
      rw [← neg_div, div_le_div_iff_of_pos_right hx.1]
      linarith
    · intro x hx
      exact neg_le_neg (hMsq x hx.1 (hx.2.trans (hr0R.trans hR1)))
  -- step 2: `f² → 0`
  have hwmono : MonotoneOn (fun x => f x * f x) (Ioc 0 R) :=
    abMonotoneOn_of_hasDerivAt (convex_Ioc 0 R) (fun x hx => hwD x hx.1) (fun x hx => by
      rw [interior_Ioc] at hx
      exact div_nonneg (hh0 x hx.1 hx.2.le) hx.1.le)
  have hwsmall : ∀ ε, 0 < ε → ∃ r0, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 → f r * f r < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hge : ∀ x, 0 < x → x ≤ R → ε ≤ f x * f x := by
      intro x hx hxR
      obtain ⟨r, hr, hrx, hεr⟩ := hcon x hx
      exact hεr.trans (hwmono ⟨hr, hrx.trans hxR⟩ ⟨hx, hxR⟩ hrx)
    refine abLogGrowth_false hR0 (by positivity : 0 < ν ^ 2 * ε)
      (φ := fun x => 2 * f x * (x * deriv f x))
      (φ' := fun x => 2 * ((x * deriv f x) * (x * deriv f x) +
        (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x)) / x)
      (B := 0) (fun x hx => hhD x hx.1) ?_ (fun x hx => hh0 x hx.1 hx.2)
    intro x hx
    show ν ^ 2 * ε / x ≤ 2 * ((x * deriv f x) * (x * deriv f x) +
        (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x)) / x
    rw [div_le_div_iff_of_pos_right hx.1]
    have h1 := hp x hx.1 hx.2.le
    have h2 := hge x hx.1 hx.2.le
    have h3 := mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg (f x))
    have h4 := mul_nonneg (sq_nonneg ν) (sub_nonneg.2 h2)
    nlinarith [mul_self_nonneg (x * deriv f x)]
  have hwlim : Tendsto (fun x => f x * f x) (𝓝[>] 0) (𝓝 0) :=
    abTendsto_nhdsGT_zero (fun r _ => mul_self_nonneg _) hwsmall
  -- step 3: the energy `e` increases and is nonnegative
  have hemono : MonotoneOn
      (fun x => (x * deriv f x) * (x * deriv f x) - (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x))
      (Ioi 0) :=
    abMonotoneOn_of_hasDerivAt (convex_Ioi 0) (fun x hx => heD x hx) (fun x hx => by
      rw [interior_Ioi] at hx
      exact mul_nonneg (mul_nonneg (by positivity) (le_of_lt hx)) (mul_self_nonneg _))
  have he0 : ∀ r, 0 < r →
      0 ≤ (r * deriv f r) * (r * deriv f r) - (ν ^ 2 - k ^ 2 * r ^ 2) * (f r * f r) := by
    intro r hr
    have hlim : Tendsto (fun x => -(ν ^ 2) * (f x * f x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hwlim.const_mul (-(ν ^ 2))
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    have hm := hemono (show x ∈ Ioi (0 : ℝ) from hx.1) (show r ∈ Ioi (0 : ℝ) from hr) hx.2.le
    simp only at hm
    have : -(ν ^ 2) * (f x * f x) ≤
        (x * deriv f x) * (x * deriv f x) - (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x) := by
      nlinarith [mul_self_nonneg (x * deriv f x),
        mul_nonneg (sq_nonneg (k * x)) (mul_self_nonneg (f x))]
    linarith
  -- step 4: `e → 0`
  have hesmall : ∀ ε, 0 < ε → ∃ r0, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 →
      (r * deriv f r) * (r * deriv f r) - (ν ^ 2 - k ^ 2 * r ^ 2) * (f r * f r) < ε := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    have hge : ∀ x, 0 < x → x ≤ R →
        ε ≤ (x * deriv f x) * (x * deriv f x) - (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x) := by
      intro x hx _
      obtain ⟨r, hr, hrx, hεr⟩ := hcon x hx
      exact hεr.trans (hemono (show r ∈ Ioi (0 : ℝ) from hr) (show x ∈ Ioi (0 : ℝ) from hx) hrx)
    refine abLogGrowth_false hR0 (by positivity : 0 < 2 * ε)
      (φ := fun x => 2 * f x * (x * deriv f x))
      (φ' := fun x => 2 * ((x * deriv f x) * (x * deriv f x) +
        (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x)) / x)
      (B := 0) (fun x hx => hhD x hx.1) ?_ (fun x hx => hh0 x hx.1 hx.2)
    intro x hx
    show 2 * ε / x ≤ 2 * ((x * deriv f x) * (x * deriv f x) +
        (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x)) / x
    rw [div_le_div_iff_of_pos_right hx.1]
    have h1 := hge x hx.1 hx.2.le
    have hp0 : 0 ≤ ν ^ 2 - k ^ 2 * x ^ 2 := le_trans (by positivity) (hp x hx.1 hx.2.le)
    have h3 := mul_nonneg hp0 (mul_self_nonneg (f x))
    nlinarith
  have helim := abTendsto_nhdsGT_zero he0 hesmall
  -- conclusion
  refine ⟨abTendsto_of_mul_self hwlim, abTendsto_of_mul_self ?_⟩
  have hsum : Tendsto (fun x => ((x * deriv f x) * (x * deriv f x) -
      (ν ^ 2 - k ^ 2 * x ^ 2) * (f x * f x)) + ν ^ 2 * (f x * f x)) (𝓝[>] 0) (𝓝 0) := by
    simpa using helim.add (hwlim.const_mul (ν ^ 2))
  refine squeeze_zero' (Eventually.of_forall fun x => mul_self_nonneg _) ?_ hsum
  filter_upwards with x
  nlinarith [mul_nonneg (sq_nonneg (k * x)) (mul_self_nonneg (f x))]

/-- **Wronskian of regular solutions.** For `ν > 0`, two solutions bounded on `(0, 1]` have
vanishing Wronskian `r (f₁ f₂' − f₁' f₂)` on `r > 0`. -/
theorem ab_regular_wronskian_zero (ν k : ℝ) (hν : 0 < ν) (f₁ f₂ : ℝ → ℝ)
    (hDiff₁ : ∀ r, 0 < r → DifferentiableAt ℝ f₁ r)
    (hDiff2₁ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₁) r)
    (hRadial₁ : ∀ r, 0 < r → abRadialKinetic ν f₁ r = k ^ 2 * r ^ 2 * f₁ r)
    (hBdd₁ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₁ r| ≤ C)
    (hDiff₂ : ∀ r, 0 < r → DifferentiableAt ℝ f₂ r)
    (hDiff2₂ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₂) r)
    (hRadial₂ : ∀ r, 0 < r → abRadialKinetic ν f₂ r = k ^ 2 * r ^ 2 * f₂ r)
    (hBdd₂ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₂ r| ≤ C) :
    ∀ r, 0 < r → r * (f₁ r * deriv f₂ r - deriv f₁ r * f₂ r) = 0 := by
  have hWD : ∀ r, 0 < r → HasDerivAt
      (fun x => f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x) 0 r := fun r hr =>
    (((hDiff₁ r hr).hasDerivAt.mul (abRadial_hasDerivAt_F ν k hDiff2₂ hRadial₂ hr)).sub
      ((abRadial_hasDerivAt_F ν k hDiff2₁ hRadial₁ hr).mul (hDiff₂ r hr).hasDerivAt)).congr_deriv
      (by field_simp; ring)
  have hup := abMonotoneOn_of_hasDerivAt (convex_Ioi 0) (fun x hx => hWD x hx)
    (fun _ _ => le_rfl)
  have hdn := abMonotoneOn_of_hasDerivAt (convex_Ioi 0) (fun x hx => (hWD x hx).neg)
    (fun _ _ => by simp)
  have hconst : ∀ r t, 0 < r → 0 < t →
      f₁ t * (t * deriv f₂ t) - (t * deriv f₁ t) * f₂ t =
        f₁ r * (r * deriv f₂ r) - (r * deriv f₁ r) * f₂ r := by
    intro r t hr ht
    rcases le_total t r with h | h
    · have a := hup (show t ∈ Ioi (0 : ℝ) from ht) (show r ∈ Ioi (0 : ℝ) from hr) h
      have b := hdn (show t ∈ Ioi (0 : ℝ) from ht) (show r ∈ Ioi (0 : ℝ) from hr) h
      simp only [Pi.neg_apply] at a b
      linarith
    · have a := hup (show r ∈ Ioi (0 : ℝ) from hr) (show t ∈ Ioi (0 : ℝ) from ht) h
      have b := hdn (show r ∈ Ioi (0 : ℝ) from hr) (show t ∈ Ioi (0 : ℝ) from ht) h
      simp only [Pi.neg_apply] at a b
      linarith
  intro r hr
  obtain ⟨l1, m1⟩ := ab_regular_origin_limits ν k hν f₁ hDiff₁ hDiff2₁ hRadial₁ hBdd₁
  obtain ⟨l2, m2⟩ := ab_regular_origin_limits ν k hν f₂ hDiff₂ hDiff2₂ hRadial₂ hBdd₂
  have hlim : Tendsto (fun x => f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (l1.mul m2).sub (m1.mul l2)
  have hc : Tendsto (fun x => f₁ x * (x * deriv f₂ x) - (x * deriv f₁ x) * f₂ x)
      (𝓝[>] 0) (𝓝 (f₁ r * (r * deriv f₂ r) - (r * deriv f₁ r) * f₂ r)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht using (hconst r t hr ht).symm)
  have := tendsto_nhds_unique hc hlim
  linear_combination this

/-! ### Large-`r` amplitudes of `g'' = (c/r² − k²) g` -/

theorem abAmp_hasDerivAt {k c : ℝ} (hk : 0 < k) {g g1 : ℝ → ℝ} {r : ℝ}
    (h1 : HasDerivAt g (g1 r) r) (h2 : HasDerivAt g1 ((c * r⁻¹ ^ 2 - k ^ 2) * g r) r) :
    HasDerivAt (fun x => g x * Real.cos (k * x) - g1 x * Real.sin (k * x) / k)
      (-(c * r⁻¹ ^ 2 * g r * Real.sin (k * r) / k)) r ∧
    HasDerivAt (fun x => g x * Real.sin (k * x) + g1 x * Real.cos (k * x) / k)
      (c * r⁻¹ ^ 2 * g r * Real.cos (k * r) / k) r ∧
    HasDerivAt (fun x => g x * g x + g1 x * g1 x / k ^ 2)
      (2 * c * r⁻¹ ^ 2 * g r * g1 r / k ^ 2) r := by
  have hc := ((hasDerivAt_id' r).const_mul k).cos
  have hs := ((hasDerivAt_id' r).const_mul k).sin
  refine ⟨((h1.mul hc).sub ((h2.mul hs).div_const k)).congr_deriv ?_,
    ((h1.mul hs).add ((h2.mul hc).div_const k)).congr_deriv ?_,
    ((h1.mul h1).add ((h2.mul h2).div_const (k ^ 2))).congr_deriv ?_⟩ <;>
    · field_simp
      ring

theorem abEnergy_bound {k c g g1 s : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    |2 * c * s * g * g1 / k ^ 2| ≤ |c| / k * s * (g * g + g1 * g1 / k ^ 2) := by
  have e1 : 2 * c * s * g * g1 / k ^ 2 = (c * s / k) * (2 * g * (g1 / k)) := by
    field_simp
  have e2 : |c| / k * s * (g * g + g1 * g1 / k ^ 2) =
      (|c| * s / k) * (g * g + (g1 / k) * (g1 / k)) := by
    field_simp
  rw [e1, e2, abs_mul, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos hk]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (abs_nonneg c) hs) hk.le)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (g - g1 / k), sq_nonneg (g + g1 / k)]

theorem abConv_of_deriv_bound {r0 K : ℝ} (hr0 : 0 < r0) (hK : 0 ≤ K) {u u' : ℝ → ℝ}
    (hu : ∀ x, r0 ≤ x → HasDerivAt u (u' x) x)
    (hb : ∀ x, r0 ≤ x → |u' x| ≤ K * (x ^ 2)⁻¹) :
    ∃ A, ∀ x, r0 ≤ x → |u x - A| ≤ K / x := by
  have hlo : MonotoneOn (fun x => u x - K * x⁻¹) (Ici r0) :=
    abMonotoneOn_of_hasDerivAt (convex_Ici r0) (φ' := fun x => u' x - K * -(x ^ 2)⁻¹)
      (fun x hx => (hu x hx).sub ((hasDerivAt_inv (lt_of_lt_of_le hr0 hx).ne').const_mul K))
      (fun x hx => by
        rw [interior_Ici] at hx
        have := (abs_le.mp (hb x (le_of_lt hx))).1
        show 0 ≤ u' x - K * -(x ^ 2)⁻¹
        linarith)
  have hhi : MonotoneOn (fun x => -(u x + K * x⁻¹)) (Ici r0) :=
    abMonotoneOn_of_hasDerivAt (convex_Ici r0) (φ' := fun x => -(u' x + K * -(x ^ 2)⁻¹))
      (fun x hx => ((hu x hx).add
        ((hasDerivAt_inv (lt_of_lt_of_le hr0 hx).ne').const_mul K)).neg)
      (fun x hx => by
        rw [interior_Ici] at hx
        have := (abs_le.mp (hb x (le_of_lt hx))).2
        show 0 ≤ -(u' x + K * -(x ^ 2)⁻¹)
        linarith)
  have hKx : ∀ x, r0 ≤ x → 0 ≤ K * x⁻¹ := fun x hx =>
    mul_nonneg hK (inv_nonneg.mpr (hr0.le.trans hx))
  have hbdd : BddAbove ((fun x => u x - K * x⁻¹) '' Ici r0) := by
    refine ⟨u r0 + K * r0⁻¹, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hhi ((Set.mem_Ici.2 le_rfl) : r0 ∈ Ici r0) hx hx
    simp only at this
    have := hKx x hx
    show u x - K * x⁻¹ ≤ u r0 + K * r0⁻¹
    linarith
  refine ⟨sSup ((fun x => u x - K * x⁻¹) '' Ici r0), fun x hx => ?_⟩
  have hlow : u x - K * x⁻¹ ≤ sSup ((fun x => u x - K * x⁻¹) '' Ici r0) :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hupp : sSup ((fun x => u x - K * x⁻¹) '' Ici r0) ≤ u x + K * x⁻¹ := by
    refine csSup_le ⟨_, ⟨r0, (Set.mem_Ici.2 le_rfl), rfl⟩⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    show u t - K * t⁻¹ ≤ u x + K * x⁻¹
    rcases le_total t x with h | h
    · have := hlo ht hx h
      simp only at this
      have := hKx x hx
      linarith
    · have := hhi hx ht h
      simp only at this
      have := hKx t ht
      linarith
  rw [div_eq_mul_inv]
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Amplitudes `a = g cos(kx) − g' sin(kx)/k`, `b = g sin(kx) + g' cos(kx)/k` converge with an
`O(1/x)` error on `[r0, ∞)`. -/
theorem abAmp_limits {k c : ℝ} (hk : 0 < k) {g g1 : ℝ → ℝ}
    (hS : ∀ r, 0 < r → HasDerivAt g (g1 r) r ∧
      HasDerivAt g1 ((c * r⁻¹ ^ 2 - k ^ 2) * g r) r) {r0 : ℝ} (hr0 : 0 < r0) :
    ∃ A B K, ∀ x, r0 ≤ x →
      |g x * Real.cos (k * x) - g1 x * Real.sin (k * x) / k - A| ≤ K / x ∧
      |g x * Real.sin (k * x) + g1 x * Real.cos (k * x) / k - B| ≤ K / x := by
  have hpos : ∀ x, r0 ≤ x → 0 < x := fun x hx => lt_of_lt_of_le hr0 hx
  have hD := fun x (hx : r0 ≤ x) => abAmp_hasDerivAt hk (hS x (hpos x hx)).1 (hS x (hpos x hx)).2
  -- `E e^{K0/x}` decreases
  have hPD : ∀ x, r0 ≤ x → HasDerivAt
      (fun y => -((g y * g y + g1 y * g1 y / k ^ 2) * Real.exp (|c| / k * y⁻¹)))
      (-((2 * c * x⁻¹ ^ 2 * g x * g1 x / k ^ 2) * Real.exp (|c| / k * x⁻¹) +
        (g x * g x + g1 x * g1 x / k ^ 2) *
          (Real.exp (|c| / k * x⁻¹) * (|c| / k * -(x ^ 2)⁻¹)))) x := fun x hx =>
    ((hD x hx).2.2.mul ((hasDerivAt_inv (hpos x hx).ne').const_mul (|c| / k)).exp).neg
  have hPmono := abMonotoneOn_of_hasDerivAt (convex_Ici r0) (fun x hx => hPD x hx)
    (fun x hx => by
      rw [interior_Ici] at hx
      have hb := (abs_le.mp (abEnergy_bound (c := c) (g := g x) (g1 := g1 x) hk
        (sq_nonneg x⁻¹))).2
      rw [inv_pow] at hb ⊢
      have hex := Real.exp_pos (|c| / k * x⁻¹)
      have := mul_nonneg hex.le (sub_nonneg.2 hb)
      nlinarith)
  set M := (g r0 * g r0 + g1 r0 * g1 r0 / k ^ 2) * Real.exp (|c| / k * r0⁻¹) with hMdef
  have hE0 : ∀ x, 0 ≤ g x * g x + g1 x * g1 x / k ^ 2 := fun x =>
    add_nonneg (mul_self_nonneg _) (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
  have hEM : ∀ x, r0 ≤ x → g x * g x + g1 x * g1 x / k ^ 2 ≤ M := by
    intro x hx
    have := hPmono ((Set.mem_Ici.2 le_rfl) : r0 ∈ Ici r0) hx hx
    simp only at this
    have h1 : 1 ≤ Real.exp (|c| / k * x⁻¹) :=
      Real.one_le_exp (mul_nonneg (div_nonneg (abs_nonneg c) hk.le)
        (inv_nonneg.mpr (hpos x hx).le))
    have := le_mul_of_one_le_right (hE0 x) h1
    linarith
  have hgM : ∀ x, r0 ≤ x → |g x| ≤ Real.sqrt M := fun x hx => by
    apply Real.abs_le_sqrt
    have := hEM x hx
    have := div_nonneg (mul_self_nonneg (g1 x)) (sq_nonneg k)
    nlinarith
  have hK : 0 ≤ |c| / k * Real.sqrt M :=
    mul_nonneg (div_nonneg (abs_nonneg c) hk.le) (Real.sqrt_nonneg _)
  have key : ∀ x, r0 ≤ x → ∀ t : ℝ, |t| ≤ 1 →
      |c * x⁻¹ ^ 2 * g x * t / k| ≤ |c| / k * Real.sqrt M * (x ^ 2)⁻¹ := by
    intro x hx t ht
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ x⁻¹ ^ 2), ← inv_pow]
    have hg := hgM x hx
    calc |c| * x⁻¹ ^ 2 * |g x| * |t| ≤ |c| * x⁻¹ ^ 2 * Real.sqrt M * 1 := by gcongr
      _ = |c| / k * Real.sqrt M * x⁻¹ ^ 2 * k := by field_simp
  obtain ⟨A, hA⟩ := abConv_of_deriv_bound hr0 hK (fun x hx => (hD x hx).1) (fun x hx => by
    rw [abs_neg]; exact key x hx _ (Real.abs_sin_le_one _))
  obtain ⟨B, hB⟩ := abConv_of_deriv_bound hr0 hK (fun x hx => (hD x hx).2.1) (fun x hx =>
    key x hx _ (Real.abs_cos_le_one _))
  exact ⟨A, B, _, fun x hx => ⟨hA x hx, hB x hx⟩⟩

/-- Zero asymptotic amplitudes force the zero solution. -/
theorem abAmp_zero {k c : ℝ} (hk : 0 < k) {g g1 : ℝ → ℝ}
    (hS : ∀ r, 0 < r → HasDerivAt g (g1 r) r ∧
      HasDerivAt g1 ((c * r⁻¹ ^ 2 - k ^ 2) * g r) r)
    (ha : Tendsto (fun x => g x * Real.cos (k * x) - g1 x * Real.sin (k * x) / k) atTop (𝓝 0))
    (hb : Tendsto (fun x => g x * Real.sin (k * x) + g1 x * Real.cos (k * x) / k) atTop (𝓝 0)) :
    ∀ r, 0 < r → g r = 0 := by
  intro r hr
  have hE : Tendsto (fun x => g x * g x + g1 x * g1 x / k ^ 2) atTop (𝓝 0) := by
    have h := (ha.mul ha).add (hb.mul hb)
    rw [mul_zero, add_zero] at h
    refine h.congr fun x => ?_
    have hsc := Real.sin_sq_add_cos_sq (k * x)
    field_simp
    linear_combination (g x * g x * k ^ 2 + g1 x * g1 x) * hsc
  have hND : ∀ x, r ≤ x → HasDerivAt
      (fun y => (g y * g y + g1 y * g1 y / k ^ 2) * Real.exp (-(|c| / k) * y⁻¹))
      ((2 * c * x⁻¹ ^ 2 * g x * g1 x / k ^ 2) * Real.exp (-(|c| / k) * x⁻¹) +
        (g x * g x + g1 x * g1 x / k ^ 2) *
          (Real.exp (-(|c| / k) * x⁻¹) * (-(|c| / k) * -(x ^ 2)⁻¹))) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hr hx
    exact (abAmp_hasDerivAt hk (hS x hx0).1 (hS x hx0).2).2.2.mul
      ((hasDerivAt_inv hx0.ne').const_mul (-(|c| / k))).exp
  have hNmono := abMonotoneOn_of_hasDerivAt (convex_Ici r) (fun x hx => hND x hx)
    (fun x hx => by
      rw [interior_Ici] at hx
      have hb := (abs_le.mp (abEnergy_bound (c := c) (g := g x) (g1 := g1 x) hk
        (sq_nonneg x⁻¹))).1
      rw [inv_pow] at hb ⊢
      have hex := Real.exp_pos (-(|c| / k) * x⁻¹)
      have := mul_nonneg hex.le (neg_le_iff_add_nonneg.mp hb)
      nlinarith)
  have hE0 : ∀ x, 0 ≤ g x * g x + g1 x * g1 x / k ^ 2 := fun x =>
    add_nonneg (mul_self_nonneg _) (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
  have hN : (g r * g r + g1 r * g1 r / k ^ 2) * Real.exp (-(|c| / k) * r⁻¹) ≤ 0 := by
    refine ge_of_tendsto hE (eventually_atTop.2 ⟨r, fun t ht => ?_⟩)
    have h1 := hNmono ((Set.mem_Ici.2 le_rfl) : r ∈ Ici r) ht ht
    simp only at h1
    have h2 : Real.exp (-(|c| / k) * t⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ |c| / k * t⁻¹ :=
        mul_nonneg (div_nonneg (abs_nonneg c) hk.le) (inv_nonneg.mpr (hr.le.trans ht))
      linarith)
    have := mul_le_of_le_one_right (hE0 t) h2
    linarith
  have hEr : g r * g r + g1 r * g1 r / k ^ 2 ≤ 0 := by
    by_contra hneg
    push Not at hneg
    have := mul_pos hneg (Real.exp_pos (-(|c| / k) * r⁻¹))
    linarith
  have := div_nonneg (mul_self_nonneg (g1 r)) (sq_nonneg k)
  exact mul_self_eq_zero.mp (le_antisymm (by linarith) (mul_self_nonneg _))

/-- Liouville conjugation `g = √r f` at any real order `ν`. -/
theorem abRadial_conj (ν k : ℝ) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ∀ r, 0 < r → HasDerivAt (fun r => Real.sqrt r * f r)
        ((fun r => 1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r) r) r ∧
      HasDerivAt (fun r => 1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r)
        (((ν ^ 2 - 1 / 4) * r⁻¹ ^ 2 - k ^ 2) * (Real.sqrt r * f r)) r := by
  intro r hr
  refine ⟨(Real.hasDerivAt_sqrt hr.ne').mul (hDiff r hr).hasDerivAt, ?_⟩
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hs := Real.hasDerivAt_sqrt hr.ne'
  have h2 : HasDerivAt (fun x => 2 * Real.sqrt x) (2 * (1 / (2 * Real.sqrt r))) r :=
    hs.const_mul 2
  have hinv := h2.inv (by positivity)
  have hd := (hinv.mul (hDiff r hr).hasDerivAt).add (hs.mul (hDiff2 r hr).hasDerivAt)
  have hfun : ((fun x => 2 * Real.sqrt x)⁻¹ * f + (fun x => Real.sqrt x) * deriv f) =
      fun r => 1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r := by
    funext x; simp [one_div]
  rw [hfun] at hd
  convert hd using 1
  set q := Real.sqrt r with hqdef
  have hr2 : r = q ^ 2 := (Real.sq_sqrt hr.le).symm
  have hE := hRadial r hr
  unfold abRadialKinetic at hE
  have h4 : q ^ 4 = r ^ 2 := by rw [hr2]; ring
  have h2' : q ^ 2 = r := hr2.symm
  have key : deriv (deriv f) r =
      (ν ^ 2 * f r - q ^ 2 * deriv f r - k ^ 2 * q ^ 4 * f r) / q ^ 4 := by
    rw [eq_div_iff (by positivity)]
    linear_combination -hE + (deriv (deriv f) r + k ^ 2 * f r) * h4 + deriv f r * h2'
  simp only [Pi.inv_apply]
  rw [key, show r⁻¹ = (q ^ 2)⁻¹ by rw [← hr2]]
  field_simp
  ring

/-! ### Main results -/

/-- **Asymptotic standing wave of every channel.** For any real order `ν` and `k > 0`, every
solution of the radial equation on `r > 0` satisfies
`√r f(r) = A cos(kr) + B sin(kr) + O(1/r)` on `r ≥ 1`, and the amplitudes vanish only for the
zero solution. -/
theorem ab_radial_asymptotic_amplitude (ν k : ℝ) (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic ν f r = k ^ 2 * r ^ 2 * f r) :
    ∃ A B C : ℝ, (∀ r, 1 ≤ r →
        |Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
      (A = 0 → B = 0 → ∀ r, 0 < r → f r = 0) := by
  have hS := abRadial_conj ν k f hDiff hDiff2 hRadial
  obtain ⟨A, B, K, hAB⟩ := abAmp_limits hk hS one_pos
  refine ⟨A, B, 2 * K, fun r hr => ?_, fun hA hB => ?_⟩
  · obtain ⟨h1, h2⟩ := hAB r hr
    have hsc := Real.sin_sq_add_cos_sq (k * r)
    have e : Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r)) =
        (Real.sqrt r * f r * Real.cos (k * r) -
          (1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r) * Real.sin (k * r) / k - A) *
          Real.cos (k * r) +
        (Real.sqrt r * f r * Real.sin (k * r) +
          (1 / (2 * Real.sqrt r) * f r + Real.sqrt r * deriv f r) * Real.cos (k * r) / k - B) *
          Real.sin (k * r) := by
      linear_combination (-(Real.sqrt r * f r)) * hsc
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hc := Real.abs_cos_le_one (k * r)
    have hs := Real.abs_sin_le_one (k * r)
    have hK0 : 0 ≤ K / r := (abs_nonneg _).trans h1
    calc _ ≤ K / r * 1 + K / r * 1 :=
          add_le_add (mul_le_mul h1 hc (abs_nonneg _) hK0) (mul_le_mul h2 hs (abs_nonneg _) hK0)
      _ = 2 * K / r := by ring
  · subst hA hB
    have hz := abAmp_zero hk hS (abTendsto_of_bound (fun x hx => (hAB x hx).1))
      (abTendsto_of_bound (fun x hx => (hAB x hx).2))
    intro r hr
    have := hz r hr
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (Real.sqrt_pos.mpr hr).ne'
    · exact h

/-- **Regular solutions of every positive order are unique up to scale.** For real `ν > 0` and
`k > 0`, if `f₁` and `f₂` solve the radial equation on `r > 0`, are twice differentiable there,
are bounded on `(0, 1]`, and `f₁` is not identically zero, then `f₂` is a real multiple of `f₁`. -/
theorem ab_general_order_regular_unique (ν k : ℝ) (hν : 0 < ν) (hk : 0 < k) (f₁ f₂ : ℝ → ℝ)
    (hDiff₁ : ∀ r, 0 < r → DifferentiableAt ℝ f₁ r)
    (hDiff2₁ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₁) r)
    (hRadial₁ : ∀ r, 0 < r → abRadialKinetic ν f₁ r = k ^ 2 * r ^ 2 * f₁ r)
    (hBdd₁ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₁ r| ≤ C)
    (hDiff₂ : ∀ r, 0 < r → DifferentiableAt ℝ f₂ r)
    (hDiff2₂ : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f₂) r)
    (hRadial₂ : ∀ r, 0 < r → abRadialKinetic ν f₂ r = k ^ 2 * r ^ 2 * f₂ r)
    (hBdd₂ : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f₂ r| ≤ C)
    (hne : ∃ r, 0 < r ∧ f₁ r ≠ 0) :
    ∃ c : ℝ, ∀ r, 0 < r → f₂ r = c * f₁ r := by
  have hS₁ := abRadial_conj ν k f₁ hDiff₁ hDiff2₁ hRadial₁
  have hS₂ := abRadial_conj ν k f₂ hDiff₂ hDiff2₂ hRadial₂
  have hW := ab_regular_wronskian_zero ν k hν f₁ f₂ hDiff₁ hDiff2₁ hRadial₁ hBdd₁
    hDiff₂ hDiff2₂ hRadial₂ hBdd₂
  obtain ⟨A₁, B₁, K₁, h₁⟩ := abAmp_limits hk hS₁ one_pos
  obtain ⟨A₂, B₂, K₂, h₂⟩ := abAmp_limits hk hS₂ one_pos
  have ta₁ := abTendsto_of_bound (fun x hx => (h₁ x hx).1)
  have tb₁ := abTendsto_of_bound (fun x hx => (h₁ x hx).2)
  have ta₂ := abTendsto_of_bound (fun x hx => (h₂ x hx).1)
  have tb₂ := abTendsto_of_bound (fun x hx => (h₂ x hx).2)
  -- the amplitudes are parallel
  have hpar : A₁ * B₂ - A₂ * B₁ = 0 := by
    have hlim := (ta₁.mul tb₂).sub (ta₂.mul tb₁)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hsc := Real.sin_sq_add_cos_sq (k * x)
    have hw := hW x hx
    have hq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    linear_combination
      (-((Real.sqrt x * f₁ x * (1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
        (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x) * (Real.sqrt x * f₂ x)) / k)) *
        hsc + (-((f₁ x * deriv f₂ x - deriv f₁ x * f₂ x) / k)) * hq + (-1 / k) * hw
  -- `f₁` has a nonzero amplitude
  have hnz : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr, hfr⟩ := hne
    rw [hcon.1] at ta₁
    rw [hcon.2] at tb₁
    have := abAmp_zero hk hS₁ ta₁ tb₁ r hr
    rcases mul_eq_zero.mp this with h | h
    · exact (Real.sqrt_pos.mpr hr).ne' h
    · exact hfr h
  have hc : ∃ c : ℝ, A₂ - c * A₁ = 0 ∧ B₂ - c * B₁ = 0 := by
    rcases hnz with hA | hB
    · refine ⟨A₂ / A₁, by field_simp; ring, ?_⟩
      field_simp
      linear_combination hpar
    · by_cases hA : A₁ = 0
      · have hA2 : A₂ = 0 := by
          rw [hA, zero_mul, zero_sub, neg_eq_zero] at hpar
          exact (mul_eq_zero.mp hpar).resolve_right hB
        exact ⟨B₂ / B₁, by rw [hA, hA2]; ring, by field_simp; ring⟩
      · refine ⟨A₂ / A₁, by field_simp; ring, ?_⟩
        field_simp
        linear_combination hpar
  obtain ⟨c, hcA, hcB⟩ := hc
  refine ⟨c, fun r hr => ?_⟩
  -- `g₂ − c g₁` has zero amplitudes
  have hSd : ∀ r, 0 < r →
      HasDerivAt (fun x => Real.sqrt x * f₂ x - c * (Real.sqrt x * f₁ x))
        ((1 / (2 * Real.sqrt r) * f₂ r + Real.sqrt r * deriv f₂ r) -
          c * (1 / (2 * Real.sqrt r) * f₁ r + Real.sqrt r * deriv f₁ r)) r ∧
      HasDerivAt (fun x => (1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
          c * (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x))
        (((ν ^ 2 - 1 / 4) * r⁻¹ ^ 2 - k ^ 2) *
          (Real.sqrt r * f₂ r - c * (Real.sqrt r * f₁ r))) r := fun r hr =>
    ⟨(hS₂ r hr).1.sub ((hS₁ r hr).1.const_mul c),
      ((hS₂ r hr).2.sub ((hS₁ r hr).2.const_mul c)).congr_deriv (by ring)⟩
  have ta : Tendsto (fun x => (Real.sqrt x * f₂ x - c * (Real.sqrt x * f₁ x)) * Real.cos (k * x) -
      ((1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
        c * (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x)) *
        Real.sin (k * x) / k) atTop (𝓝 0) := by
    rw [← hcA]
    exact (ta₂.sub (ta₁.const_mul c)).congr fun x => by ring
  have tb : Tendsto (fun x => (Real.sqrt x * f₂ x - c * (Real.sqrt x * f₁ x)) * Real.sin (k * x) +
      ((1 / (2 * Real.sqrt x) * f₂ x + Real.sqrt x * deriv f₂ x) -
        c * (1 / (2 * Real.sqrt x) * f₁ x + Real.sqrt x * deriv f₁ x)) *
        Real.cos (k * x) / k) atTop (𝓝 0) := by
    rw [← hcB]
    exact (tb₂.sub (tb₁.const_mul c)).congr fun x => by ring
  have hz := abAmp_zero hk hSd ta tb r hr
  have hq0 := (Real.sqrt_pos.mpr hr).ne'
  have : Real.sqrt r * (f₂ r - c * f₁ r) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hq0
  · linear_combination h

/-- **Aharonov–Bohm channels at non-integer flux.** For non-integer normalized flux `α`, every
channel `m` and `k > 0`: a regular radial solution (twice differentiable on `r > 0`, bounded on
`(0, 1]`, not identically zero) has a nonzero asymptotic standing wave
`√r f(r) = A cos(kr) + B sin(kr) + O(1/r)`, and every regular solution of the same channel is a
real multiple of it. So the asymptotic phase of the regular solution is fixed by `(α, m, k)`. -/
theorem ab_flux_channel_regular_phase (α : ℝ) (hα : ∀ n : ℤ, (n : ℝ) ≠ α) (m : ℤ) (k : ℝ)
    (hk : 0 < k) (f : ℝ → ℝ)
    (hDiff : ∀ r, 0 < r → DifferentiableAt ℝ f r)
    (hDiff2 : ∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r)
    (hRadial : ∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f r = k ^ 2 * r ^ 2 * f r)
    (hBdd : ∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C)
    (hne : ∃ r, 0 < r ∧ f r ≠ 0) :
    (∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ r, 1 ≤ r →
        |Real.sqrt r * f r - (A * Real.cos (k * r) + B * Real.sin (k * r))| ≤ C / r) ∧
    ∀ f' : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f' r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f') r) →
      (∀ r, 0 < r → abRadialKinetic |(m : ℝ) - α| f' r = k ^ 2 * r ^ 2 * f' r) →
      (∃ C, ∀ r, 0 < r → r ≤ 1 → |f' r| ≤ C) →
      ∃ c : ℝ, ∀ r, 0 < r → f' r = c * f r := by
  have hν : 0 < |(m : ℝ) - α| := abs_pos.mpr (sub_ne_zero.mpr (hα m))
  refine ⟨?_, fun f' h1 h2 h3 h4 =>
    ab_general_order_regular_unique _ k hν hk f f' hDiff hDiff2 hRadial hBdd h1 h2 h3 h4 hne⟩
  obtain ⟨A, B, C, hb, hz⟩ := ab_radial_asymptotic_amplitude _ k hk f hDiff hDiff2 hRadial
  refine ⟨A, B, C, ?_, hb⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr, hfr⟩ := hne
  exact hfr (hz hcon.1 hcon.2 r hr)

end Coelestis.AdvancedQuantum
