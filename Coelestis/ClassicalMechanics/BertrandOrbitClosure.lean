import Coelestis.ClassicalMechanics.BertrandApsidalClosure
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# CM-11 · Bertrand: the second condition from closure of the true orbits

**Theory.** Step 2 of Bertrand's theorem (1873): if every bounded orbit near a circular orbit
closes, the force is the inverse-square law or the harmonic law. CM-11.8–CM-11.13 derived this
from the Lindstedt–Poincaré expansion with two explicit inputs, `hres` (the third-order ansatz
solves Binet's equation to `o(ε³)`) and `hexp` (the true radial frequency is
`β + ω₂ ε² + o(ε²)`). Here both are removed: the true orbits are constructed, their period is
expanded to second order in the amplitude, and closure is stated on the orbits themselves.

**Setting.** Binet's equation `u'' + u = J(u)` in the orbital angle, normalized so that `u = 1` is
the circular orbit: `J` is `C⁴` near `1`, `J(1) = 1`, with Taylor coefficients `J₁, J₂, J₃` at `1`
and `β² = 1 - J₁ > 0` (stable circular orbit). Write `f(x) = J(1 + x) - 1 - x`, `α₂ = J₂/2`,
`α₃ = J₃/6`. "The orbits within `r` of the circle are closed" means: every solution `u` (with
`u' ` and `u''` given by `HasDerivAt`) satisfying `|u θ - 1| < r` for all `θ` is periodic in `θ`
with period `2π m` for some positive integer `m`.

**Route.** One-dimensional Morse lemma, explicit orbit, period integral:

* `morse_coordinate_exists`: the effective potential `V(x) = -∫₀ˣ f` is `β² s² / 2` in a `C³`
  coordinate `x = h(s)`; `V(x) = x² ∫₀¹ (1 - t) V''(t x) dt`, `g(x) = x √W(x)`, `h = g⁻¹` by the
  inverse function theorem. In derivative form `f(h s) h'(s) = -β² s`.
* `morse_coordinate_coefficients`: with `h'(s) = 1 + 2 h₂ s + 3 h₃ s² + o(s²)`, the identity
  forces `3 β² h₂ = α₂` and `36 β⁴ h₃ = 10 α₂² + 9 β² α₃`.
* `binet_orbit_of_morse`: for `|a| < ρ`, `Θ(ψ) = ∫₀^ψ h'(a sin φ)/β dφ` is an increasing bijection
  of `ℝ`; with `ψ = Θ⁻¹`, `u = 1 + h(a sin ψ)` solves Binet's equation exactly (`u' = β a cos ψ`),
  has period `T(a) = ∫₀^{2π} h'(a sin φ)/β dφ`, and (for `a ≠ 0`) every period is an integer
  multiple of `T(a)`.
* `period_integral_expansion`: `∫₀^{2π} h'(a sin φ) dφ = 2π + 3π h₃ a² + o(a²)`.
* `binet_frequency_expansion` (`hexp` derived): `Ω(a) = 2π / T(a) = β + ω₂ a² + o(a²)` with
  `24 β³ ω₂ = -(10 α₂² + 9 β² α₃)`, the value of CM-11.8.
* `bertrand_condition_of_orbit_closure`: closure of all orbits within `r` of the circle forces
  `T(a)/2π ∈ ℚ` for small `a > 0`, hence `T` constant, hence `h₃ = 0`, i.e.
  `10 α₂² + 9 β² α₃ = 0`.
* `bertrand_exponent_of_orbit_closure`: for `J(u) = u ^ (-p - 2)` this gives `p = -2` or `p = 1`.
* `bertrand_of_orbit_closure`: CM-11.13 with `hres`, `hexp` and the closure statement on `Ω`
  replaced by closure of the true orbits of `u'' + u = c F(1/u) / u²` about `u = 1`.

**Amplitude parametrization.** `a` is the amplitude in the Morse coordinate (`a² = 2E/β²` for the
orbit energy `E` of the radial motion); the orbit satisfies `|u - 1| ≤ 2|a|`. It agrees with the
first-harmonic amplitude `ε` of CM-11.9 to first order, so the `ε²` coefficient is the same, but
that identification is not proved here and is not needed: the closure argument uses `a` directly.

**Assumptions not derived here.** The reduction from Newton's equations to Binet's equation, as
in CM-11.1–CM-11.13. The near-circular closure `hclose` of CM-11.6 (rationality of the linearized
apsidal angle at every radius) is still an input of `bertrand_of_orbit_closure`; closure of the
true orbits is used only about the circle of radius `1`.

See Bertrand (1873), translated by Santos, Soares and Tort (2011); Landau and Lifshitz,
*Mechanics*, §11–12 (period as an energy integral) and §28 (anharmonic frequency shift)
[UNVERIFIED: textbook passages not read in this round].
-/

namespace Coelestis.ClassicalMechanics

open Filter Topology Asymptotics Set Real

/-- If `g(0) = 0` and `g' = o(s²)` near `0`, then `g = o(s³)` (mean value theorem). -/
private theorem isLittleO_cube_of_deriv {g g' : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt g (g' s) s) (h0 : g 0 = 0)
    (hg' : g' =o[𝓝 0] fun s => s ^ 2) : g =o[𝓝 0] fun s => s ^ 3 := by
  rw [isLittleO_iff] at hg' ⊢
  intro c hc
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (hg' hc)
  refine Metric.eventually_nhds_iff.2 ⟨min δ ρ, lt_min hδ hρ, fun s hs => ?_⟩
  have hs' : |s| < min δ ρ := by simpa [Real.dist_eq] using hs
  have hball : ∀ t ∈ Metric.closedBall (0 : ℝ) |s|, |t| ≤ |s| := by
    intro t ht; simpa [Real.dist_eq] using ht
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g') (C := c * s ^ 2)
    (s := Metric.closedBall (0 : ℝ) |s|) (x := 0) (y := s)
    (fun t ht => by
      have h1 := hball t ht
      have h2 : |t| < ρ := lt_of_le_of_lt h1 (lt_of_lt_of_le hs' (min_le_right _ _))
      exact (hg t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).hasDerivWithinAt)
    (fun t ht => by
      have h1 := hball t ht
      have h2 := hδb (show dist t 0 < δ by
        rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt h1 (lt_of_lt_of_le hs' (min_le_left _ _)))
      have h3 : t ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs t, ← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg t) h1 2
      calc ‖g' t‖ ≤ c * ‖t ^ 2‖ := h2
        _ ≤ c * s ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
          exact mul_le_mul_of_nonneg_left h3 hc.le)
    (convex_closedBall _ _) (Metric.mem_closedBall_self (abs_nonneg s))
    (by simp)
  rw [h0, sub_zero, sub_zero] at key
  calc ‖g s‖ ≤ c * s ^ 2 * ‖s‖ := key
    _ = c * ‖s ^ 3‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← sq_abs s]; ring

/-- Coefficient extraction: `c₂ s² + c₃ s³ + s⁴ r(s) = o(s³)` with `r` continuous forces
`c₂ = c₃ = 0`. -/
private theorem coeffs_zero_of_isLittleO {c₂ c₃ : ℝ} {r : ℝ → ℝ} (hr : Continuous r)
    (h : (fun s => c₂ * s ^ 2 + c₃ * s ^ 3 + s ^ 4 * r s) =o[𝓝 0] fun s => s ^ 3) :
    c₂ = 0 ∧ c₃ = 0 := by
  have h2 : (fun s => c₂ * s ^ 2 + c₃ * s ^ 3 + s ^ 4 * r s) =o[𝓝 0] fun s => s ^ 2 :=
    h.trans (isLittleO_pow_pow (by norm_num : 2 < 3))
  have hc₂ : c₂ = 0 := by
    have e : Tendsto (fun s => c₂ + c₃ * s + s ^ 2 * r s) (𝓝[≠] 0) (𝓝 c₂) := by
      have hc : Continuous (fun s => c₂ + c₃ * s + s ^ 2 * r s) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (e.congr' ?_) (h2.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [eq_div_iff (pow_ne_zero 2 hs')]; ring
  refine ⟨hc₂, ?_⟩
  have e : Tendsto (fun s => c₃ + s * r s) (𝓝[≠] 0) (𝓝 c₃) := by
    have hc : Continuous (fun s => c₃ + s * r s) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (e.congr' ?_) (h.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  rw [eq_div_iff (pow_ne_zero 3 hs'), hc₂]; ring

/-- **Taylor coefficients of the Morse coordinate.** Let `x = h(s)` be a coordinate near the
circular orbit with `h(0) = 0` in which the Binet force `f(x) = J(1 + x) - 1 - x` becomes linear
in the sense `f(h s) h'(s) = -β² s` (equivalently, the effective potential is `β² s² / 2`). If
`h'(s) = 1 + 2 h₂ s + 3 h₃ s² + o(s²)`, then `h₂`, `h₃` are fixed by the Taylor coefficients of `J`:
`3 β² h₂ = α₂` and `36 β⁴ h₃ = 10 α₂² + 9 β² α₃` with `α₂ = J₂/2`, `α₃ = J₃/6`. -/
theorem morse_coordinate_coefficients {J h h' : ℝ → ℝ} {J₁ J₂ J₃ β ρ h₂ h₃ : ℝ}
    (hβ : β ^ 2 = 1 - J₁)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    (hρ : 0 < ρ) (hh : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s) (h0 : h 0 = 0)
    (hM : ∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s)
    (hT : (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2) :
    3 * β ^ 2 * h₂ = J₂ / 2 ∧ 36 * β ^ 4 * h₃ = 10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6) := by
  have h0mem : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  have hPd : ∀ s, HasDerivAt (fun s => s + h₂ * s ^ 2 + h₃ * s ^ 3)
      (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2) s := by
    intro s
    have := ((hasDerivAt_id' s).add ((hasDerivAt_pow 2 s).const_mul h₂)).add
      ((hasDerivAt_pow 3 s).const_mul h₃)
    convert this using 1
    norm_num
    ring
  have hE : (fun s => h s - (s + h₂ * s ^ 2 + h₃ * s ^ 3)) =o[𝓝 0] fun s => s ^ 3 :=
    isLittleO_cube_of_deriv hρ (fun s hs => (hh s hs).sub (hPd s)) (by simp [h0]) hT
  have hO : h =O[𝓝 0] fun s => s := by
    simpa [h0] using (hh 0 h0mem).isBigO_sub
  have htend : Tendsto h (𝓝 0) (𝓝 0) := by
    have := (hh 0 h0mem).continuousAt.tendsto; rwa [h0] at this
  have hR : (fun s => J (1 + h s) - (1 + J₁ * h s + J₂ / 2 * h s ^ 2 + J₃ / 6 * h s ^ 3))
      =o[𝓝 0] fun s => s ^ 3 :=
    (hJ.comp_tendsto htend).trans_isBigO (hO.pow 3)
  have hPt : Tendsto (fun s : ℝ => s + h₂ * s ^ 2 + h₃ * s ^ 3) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s + h₂ * s ^ 2 + h₃ * s ^ 3) := by fun_prop
    simpa using hc.tendsto 0
  have hh'O : h' =O[𝓝 0] fun _ => (1 : ℝ) := by
    have hQ : Tendsto (fun s : ℝ => 1 + 2 * h₂ * s + 3 * h₃ * s ^ 2) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun s : ℝ => 1 + 2 * h₂ * s + 3 * h₃ * s ^ 2) := by fun_prop
      simpa using hc.tendsto 0
    have hs2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    have h1 := (hT.trans_tendsto hs2).add hQ
    rw [zero_add] at h1
    exact (h1.congr fun s => by ring).isBigO_one ℝ
  have hB : (fun s => -β ^ 2 + (J₂ / 2) * (h s + (s + h₂ * s ^ 2 + h₃ * s ^ 3))
      + (J₃ / 6) * (h s ^ 2 + h s * (s + h₂ * s ^ 2 + h₃ * s ^ 3) + (s + h₂ * s ^ 2 + h₃ * s ^ 3) ^ 2))
      =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((tendsto_const_nhds.add ((htend.add hPt).const_mul (J₂ / 2))).add
      ((((htend.pow 2).add (htend.mul hPt)).add (hPt.pow 2)).const_mul (J₃ / 6))).isBigO_one ℝ
  have hK : (fun s : ℝ => (-β ^ 2 * (1 + h₂ * s + h₃ * s ^ 2)
      + (J₂ / 2) * s * (1 + h₂ * s + h₃ * s ^ 2) ^ 2 + (J₃ / 6) * s ^ 2 * (1 + h₂ * s + h₃ * s ^ 2) ^ 3))
      =O[𝓝 0] fun _ => (1 : ℝ) := by
    have hc : Continuous (fun s : ℝ => (-β ^ 2 * (1 + h₂ * s + h₃ * s ^ 2)
      + (J₂ / 2) * s * (1 + h₂ * s + h₃ * s ^ 2) ^ 2 + (J₃ / 6) * s ^ 2 * (1 + h₂ * s + h₃ * s ^ 2) ^ 3)) := by
      fun_prop
    exact (hc.tendsto 0).isBigO_one ℝ
  have t1 := ((hR.mul_isBigO hh'O).neg_left).congr_right (g₂ := fun s : ℝ => s ^ 3)
    (fun s => mul_one _)
  have t2 := (((hE.mul_isBigO hB).mul_isBigO hh'O).neg_left).congr_right
    (g₂ := fun s : ℝ => s ^ 3) (fun s => by ring)
  have t3 := ((((isBigO_refl (fun s : ℝ => s) (𝓝 0)).mul hK).mul_isLittleO hT).neg_left).congr_right
    (g₂ := fun s : ℝ => s ^ 3) (fun s => by ring)
  have hsum := (t1.add t2).add t3
  have hG : (fun s => ((J₂ / 2) - 3 * β ^ 2 * h₂) * s ^ 2
      + (4 * (J₂ / 2) * h₂ + (J₃ / 6) - 2 * β ^ 2 * h₂ ^ 2 - 4 * β ^ 2 * h₃) * s ^ 3
      + s ^ 4 * (2*(J₂ / 2)*h₂^3*s + 7*(J₂ / 2)*h₂^2*h₃*s^2 + 5*(J₂ / 2)*h₂^2 + 8*(J₂ / 2)*h₂*h₃^2*s^3
        + 12*(J₂ / 2)*h₂*h₃*s + 3*(J₂ / 2)*h₃^3*s^4 + 7*(J₂ / 2)*h₃^2*s^2 + 5*(J₂ / 2)*h₃ + 2*(J₃ / 6)*h₂^4*s^3
        + 9*(J₃ / 6)*h₂^3*h₃*s^4 + 7*(J₃ / 6)*h₂^3*s^2 + 15*(J₃ / 6)*h₂^2*h₃^2*s^5 + 24*(J₃ / 6)*h₂^2*h₃*s^3
        + 9*(J₃ / 6)*h₂^2*s + 11*(J₃ / 6)*h₂*h₃^3*s^6 + 27*(J₃ / 6)*h₂*h₃^2*s^4 + 21*(J₃ / 6)*h₂*h₃*s^2 + 5*(J₃ / 6)*h₂
        + 3*(J₃ / 6)*h₃^4*s^7 + 10*(J₃ / 6)*h₃^3*s^5 + 12*(J₃ / 6)*h₃^2*s^3 + 6*(J₃ / 6)*h₃*s - 5*β^2*h₂*h₃
        - 3*β^2*h₃^2*s)) =o[𝓝 0] fun s => s ^ 3 := by
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhds (by linarith : -ρ < 0) hρ] with s hs
    have hm := hM s hs
    linear_combination (-1 : ℝ) * hm + (h s * h' s) * hβ
  obtain ⟨e2, e3⟩ := coeffs_zero_of_isLittleO (by fun_prop) hG
  refine ⟨by linear_combination -e2, ?_⟩
  linear_combination (-9 * β ^ 2) * e3 + (-10 * (J₂ / 2) + 6 * β ^ 2 * h₂) * e2

/-- **Period integral, second order.** If `h'(s) = 1 + 2 h₂ s + 3 h₃ s² + o(s²)` and `h'` is
continuous near `0`, then `∫₀^{2π} h'(a sin φ) dφ = 2π + 3π h₃ a² + o(a²)`. -/
theorem period_integral_expansion {h' : ℝ → ℝ} {ρ h₂ h₃ : ℝ} (hρ : 0 < ρ)
    (hh'c : ContinuousOn h' (Ioo (-ρ) ρ))
    (hT : (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2) :
    (fun a => (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ)) - (2 * π + 3 * π * h₃ * a ^ 2))
      =o[𝓝 0] fun a => a ^ 2 := by
  rw [isLittleO_iff] at hT ⊢
  intro c hc
  have hc' : 0 < c / (2 * π) := by positivity
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (hT hc')
  refine Metric.eventually_nhds_iff.2 ⟨min δ ρ, lt_min hδ hρ, fun a ha => ?_⟩
  have ha' : |a| < min δ ρ := by simpa [Real.dist_eq] using ha
  have hsφ : ∀ φ, |a * sin φ| ≤ |a| := fun φ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one φ)
  have hmem : ∀ φ, a * sin φ ∈ Ioo (-ρ) ρ := by
    intro φ
    have : |a * sin φ| < ρ := lt_of_le_of_lt (hsφ φ) (lt_of_lt_of_le ha' (min_le_right _ _))
    exact ⟨by linarith [neg_abs_le (a * sin φ)], by linarith [le_abs_self (a * sin φ)]⟩
  have hint : IntervalIntegrable (fun φ => h' (a * sin φ)) MeasureTheory.volume 0 (2 * π) :=
    (hh'c.comp_continuous (by fun_prop) hmem).intervalIntegrable _ _
  have hQc : Continuous (fun φ => 1 + 2 * h₂ * (a * sin φ) + 3 * h₃ * (a * sin φ) ^ 2) := by
    fun_prop
  have hQ : ∫ φ in (0 : ℝ)..2 * π, (1 + 2 * h₂ * (a * sin φ) + 3 * h₃ * (a * sin φ) ^ 2)
      = 2 * π + 3 * π * h₃ * a ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ => φ - 2 * h₂ * a * cos φ + 3 * h₃ * a ^ 2 * (φ / 2 - sin φ * cos φ / 2))
      (fun φ _ => ?_) (hQc.intervalIntegrable _ _)]
    · simp; ring
    · have := (((hasDerivAt_id' φ).sub ((hasDerivAt_cos φ).const_mul (2 * h₂ * a))).add
        ((((hasDerivAt_id' φ).div_const 2).sub
          (((hasDerivAt_sin φ).mul (hasDerivAt_cos φ)).div_const 2)).const_mul (3 * h₃ * a ^ 2)))
      convert this using 1
      linear_combination (3 * h₃ * a ^ 2 / 2) * sin_sq_add_cos_sq φ
  rw [← hQ, ← intervalIntegral.integral_sub hint (hQc.intervalIntegrable _ _)]
  calc ‖∫ φ in (0 : ℝ)..2 * π, (h' (a * sin φ)
        - (1 + 2 * h₂ * (a * sin φ) + 3 * h₃ * (a * sin φ) ^ 2))‖
      ≤ c / (2 * π) * a ^ 2 * |2 * π - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => ?_
        have hd : dist (a * sin φ) 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          exact lt_of_le_of_lt (hsφ φ) (lt_of_lt_of_le ha' (min_le_left _ _))
        refine (hδb hd).trans ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ hc'.le
        rw [← sq_abs (a * sin φ), ← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg _) (hsφ φ) 2
    _ = c * ‖a ^ 2‖ := by
        rw [sub_zero, abs_of_pos (by positivity), Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a)]
        field_simp

/-- **True Binet orbits from the Morse coordinate.** Let `h` be a coordinate near the circular
orbit (`h' > 0`, `h'` continuous on `(-ρ, ρ)`) in which `f(h s) h'(s) = -β² s` for
`f(x) = J(1 + x) - 1 - x`. For each `|a| < ρ` the angle map `Θ(ψ) = ∫₀^ψ h'(a sin φ)/β dφ` is
an increasing bijection of `ℝ`; with `ψ = Θ⁻¹`, `u(θ) = 1 + h(a sin ψ(θ))` solves Binet's equation
`u'' + u = J(u)` exactly, stays at `u = 1 + h(s)` with `|s| ≤ |a|`, has period
`T(a) = ∫₀^{2π} h'(a sin φ)/β dφ` in the orbital angle, and for `a ≠ 0` every period of `u` is an
integer multiple of `T(a)`. -/
theorem binet_orbit_of_morse {J h h' : ℝ → ℝ} {β ρ a : ℝ} (hβ : 0 < β)
    (hh : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s) (hh'c : ContinuousOn h' (Ioo (-ρ) ρ))
    (hpos : ∀ s ∈ Ioo (-ρ) ρ, 0 < h' s)
    (hM : ∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s)
    (ha : |a| < ρ) :
    ∃ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) ∧ (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) ∧
      (∀ θ, ∃ s, |s| ≤ |a| ∧ u θ = 1 + h s) ∧
      Function.Periodic u (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) ∧
      (a ≠ 0 → ∀ P, Function.Periodic u P →
        ∃ n : ℤ, P = n * ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) := by
  have hsφ : ∀ φ, |a * sin φ| ≤ |a| := fun φ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one φ)
  have hmem : ∀ φ, a * sin φ ∈ Ioo (-ρ) ρ := by
    intro φ
    have : |a * sin φ| < ρ := lt_of_le_of_lt (hsφ φ) ha
    exact ⟨by linarith [neg_abs_le (a * sin φ)], by linarith [le_abs_self (a * sin φ)]⟩
  set k : ℝ → ℝ := fun φ => h' (a * sin φ) / β with hk_def
  have hk : Continuous k := (hh'c.comp_continuous (by fun_prop) hmem).div_const β
  have kpos : ∀ φ, 0 < k φ := fun φ => div_pos (hpos _ (hmem φ)) hβ
  have kper : Function.Periodic k (2 * π) := fun φ => by simp only [hk_def, sin_add_two_pi]
  set L := ∫ φ in (0 : ℝ)..2 * π, k φ with hL
  have hLpos : 0 < L :=
    intervalIntegral.intervalIntegral_pos_of_pos (hk.intervalIntegrable _ _) kpos (by positivity)
  set Θ : ℝ → ℝ := fun ψ => ∫ φ in (0 : ℝ)..ψ, k φ with hΘ
  have hΘd : ∀ ψ, HasDerivAt Θ (k ψ) ψ := fun ψ => (hk.integral_hasStrictDerivAt 0 ψ).hasDerivAt
  have hΘc : Continuous Θ := continuous_iff_continuousAt.2 fun ψ => (hΘd ψ).continuousAt
  have hmono : StrictMono Θ := strictMono_of_hasDerivAt_pos hΘd kpos
  have hΘ0 : Θ 0 = 0 := intervalIntegral.integral_same
  have hΘper : ∀ ψ, Θ (ψ + 2 * π) = Θ ψ + L := by
    intro ψ
    show (∫ φ in (0 : ℝ)..ψ + 2 * π, k φ) = (∫ φ in (0 : ℝ)..ψ, k φ) + ∫ φ in (0 : ℝ)..2 * π, k φ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 ψ)
      (hk.intervalIntegrable ψ (ψ + 2 * π)), kper.intervalIntegral_add_eq ψ 0, zero_add]
  have hΘint : ∀ n : ℤ, Θ (n * (2 * π)) = n * L := by
    have hG : Function.Periodic (fun ψ => Θ ψ - L / (2 * π) * ψ) (2 * π) := by
      intro ψ
      show Θ (ψ + 2 * π) - L / (2 * π) * (ψ + 2 * π) = Θ ψ - L / (2 * π) * ψ
      rw [hΘper, mul_add, div_mul_cancel₀ L (by positivity : (2 * π) ≠ 0)]; ring
    intro n
    have h1 := hG.int_mul_eq n
    simp only [hΘ0, mul_zero, sub_zero] at h1
    have h2 : L / (2 * π) * (n * (2 * π)) = n * L := by
      rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; ring
    linarith
  have hsurj : Function.Surjective Θ := by
    intro y
    have h1 : Θ (⌊y / L⌋ * (2 * π)) ≤ y := by
      rw [hΘint]; have := Int.floor_le (y / L); rwa [le_div_iff₀ hLpos] at this
    have h2 : y ≤ Θ (⌈y / L⌉ * (2 * π)) := by
      rw [hΘint]; have := Int.le_ceil (y / L); rwa [div_le_iff₀ hLpos] at this
    have hle : (⌊y / L⌋ : ℝ) * (2 * π) ≤ ⌈y / L⌉ * (2 * π) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Int.floor_le_ceil _) (by positivity)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hΘc.continuousOn ⟨h1, h2⟩
    exact ⟨x, hx⟩
  clear_value Θ L k
  obtain ⟨ψ, hΘψ, hψΘ, hψc⟩ : ∃ ψ : ℝ → ℝ, (∀ θ, Θ (ψ θ) = θ) ∧ (∀ x, ψ (Θ x) = x) ∧
      Continuous ψ :=
    ⟨(StrictMono.orderIsoOfSurjective Θ hmono hsurj).symm,
      fun θ => StrictMono.orderIsoOfSurjective_self_symm_apply Θ hmono hsurj θ,
      fun x => StrictMono.orderIsoOfSurjective_symm_apply_self Θ hmono hsurj x,
      (StrictMono.orderIsoOfSurjective Θ hmono hsurj).symm.continuous⟩
  have hψd : ∀ θ, HasDerivAt ψ (k (ψ θ))⁻¹ θ := fun θ =>
    HasDerivAt.of_local_left_inverse hψc.continuousAt (hΘd _) (kpos _).ne'
      (Eventually.of_forall hΘψ)
  have hψ0 : ψ 0 = 0 := by have := hψΘ 0; rwa [hΘ0] at this
  have hψper : ∀ θ, ψ (θ + L) = ψ θ + 2 * π := by
    intro θ
    have := hψΘ (ψ θ + 2 * π)
    rwa [hΘper, hΘψ] at this
  have hu : ∀ θ, HasDerivAt (fun θ => 1 + h (a * sin (ψ θ))) (β * a * cos (ψ θ)) θ := by
    intro θ
    have hs := hmem (ψ θ)
    have hne : h' (a * sin (ψ θ)) ≠ 0 := (hpos _ hs).ne'
    have hin : HasDerivAt (fun θ => a * sin (ψ θ)) (a * (cos (ψ θ) * (k (ψ θ))⁻¹)) θ :=
      ((hasDerivAt_sin (ψ θ)).comp θ (hψd θ)).const_mul a
    have h1 : HasDerivAt (fun θ => h (a * sin (ψ θ)))
        (h' (a * sin (ψ θ)) * (a * (cos (ψ θ) * (k (ψ θ))⁻¹))) θ :=
      HasDerivAt.comp (h := fun θ => a * sin (ψ θ)) θ (hh _ hs) hin
    convert h1.const_add 1 using 1
    simp only [hk_def]
    field_simp
  have hu' : ∀ θ, HasDerivAt (fun θ => β * a * cos (ψ θ))
      (J (1 + h (a * sin (ψ θ))) - (1 + h (a * sin (ψ θ)))) θ := by
    intro θ
    have hs := hmem (ψ θ)
    have hne : h' (a * sin (ψ θ)) ≠ 0 := (hpos _ hs).ne'
    have hm := hM _ hs
    have h1 : HasDerivAt (fun θ => β * a * cos (ψ θ)) (β * a * (-sin (ψ θ) * (k (ψ θ))⁻¹)) θ :=
      ((hasDerivAt_cos (ψ θ)).comp θ (hψd θ)).const_mul (β * a)
    convert h1 using 1
    simp only [hk_def]
    rw [show J (1 + h (a * sin (ψ θ))) - (1 + h (a * sin (ψ θ)))
        = -β ^ 2 * (a * sin (ψ θ)) / h' (a * sin (ψ θ)) by
      rw [eq_div_iff hne]; linear_combination hm]
    field_simp
  refine ⟨fun θ => 1 + h (a * sin (ψ θ)), fun θ => β * a * cos (ψ θ), hu, hu',
    fun θ => ⟨a * sin (ψ θ), hsφ _, rfl⟩, ?_, ?_⟩
  · intro θ
    show 1 + h (a * sin (ψ (θ + L))) = 1 + h (a * sin (ψ θ))
    rw [hψper, sin_add_two_pi]
  · intro ha0 P hP
    have h1 : HasDerivAt (fun θ => 1 + h (a * sin (ψ θ))) (β * a * cos (ψ P)) 0 := by
      have := (hu (0 + P)).comp_add_const 0 P
      rw [zero_add] at this
      convert this using 1
      funext θ; exact (hP θ).symm
    have h2 := h1.unique (hu 0)
    rw [hψ0, cos_zero, mul_one] at h2
    have hc : cos (ψ P) = 1 := by
      have hba : β * a ≠ 0 := mul_ne_zero hβ.ne' ha0
      exact mul_left_cancel₀ hba (by rw [mul_one]; exact h2)
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
    refine ⟨n, ?_⟩
    rw [← hΘψ P, ← hn, hΘint]

/-- A continuous function on `(0, δ)` with rational values is constant. -/
private theorem const_of_rat_valued_Ioo' {g : ℝ → ℝ} {δ : ℝ}
    (hg : ContinuousOn g (Ioo 0 δ)) (hrat : ∀ a ∈ Ioo 0 δ, ∃ q : ℚ, g a = q) {a b : ℝ}
    (ha : a ∈ Ioo 0 δ) (hb : b ∈ Ioo 0 δ) : g a = g b := by
  by_contra hne
  have key : ∀ {s t : ℝ}, s ∈ Ioo 0 δ → t ∈ Ioo 0 δ → ¬ g s < g t := by
    intro s t hs ht hst
    obtain ⟨r, hr, hsr, hrt⟩ := exists_irrational_btwn hst
    have hpre : IsPreconnected (g '' Ioo 0 δ) := isPreconnected_Ioo.image g hg
    obtain ⟨w, hw, rfl⟩ := hpre.Icc_subset ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ ⟨hsr.le, hrt.le⟩
    obtain ⟨q, hq⟩ := hrat w hw
    exact hr ⟨q, hq.symm⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key ha hb hlt
  · exact key hb ha hgt

/-- **Bertrand's second condition from closure of the true orbits (given the Morse coordinate).**
Under the hypotheses of `morse_coordinate_coefficients` and `binet_orbit_of_morse`, if every
solution of Binet's equation `u'' + u = J(u)` that stays within `r` of the circular orbit `u = 1`
is closed (periodic in the orbital angle with period `2π m`, `m` a positive integer), then
`10 α₂² + 9 β² α₃ = 0` (`α₂ = J₂/2`, `α₃ = J₃/6`): the frequency correction `ω₂` vanishes. -/
theorem closure_condition_of_morse {J h h' : ℝ → ℝ} {J₁ J₂ J₃ β ρ r h₂ h₃ : ℝ}
    (hβ0 : 0 < β) (hβ : β ^ 2 = 1 - J₁)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    (hρ : 0 < ρ) (hh : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s)
    (hh'c : ContinuousOn h' (Ioo (-ρ) ρ)) (hpos : ∀ s ∈ Ioo (-ρ) ρ, 0 < h' s) (h0 : h 0 = 0)
    (hM : ∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s)
    (hT : (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2)
    (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6) = 0 := by
  have hco := (morse_coordinate_coefficients hβ hJ hρ hh h0 hM hT).2
  suffices hh3 : h₃ = 0 by rw [← hco, hh3, mul_zero]
  have h0mem : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  -- amplitudes `a ∈ (0, δ)` keep the orbit within `r` of the circle
  obtain ⟨δ₁, hδ₁, hδ₁b⟩ := Metric.continuousAt_iff.1 (hh 0 h0mem).continuousAt r hr
  set δ := min δ₁ (ρ / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (by linarith)
  set T : ℝ → ℝ := fun a => ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β with hT_def
  -- rationality of `T(a) / 2π`
  have hrat : ∀ a ∈ Ioo 0 δ, ∃ q : ℚ, T a / (2 * π) = q := by
    intro a ha
    have haa : |a| = a := abs_of_pos ha.1
    have haρ : |a| < ρ := by rw [haa]; linarith [ha.2, min_le_right δ₁ (ρ / 2)]
    obtain ⟨u, u', hu, hu', hbd, hper, hmin⟩ := binet_orbit_of_morse hβ0 hh hh'c hpos hM haρ
    have hnear : ∀ θ, |u θ - 1| < r := by
      intro θ
      obtain ⟨s, hs, hus⟩ := hbd θ
      have hsd : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero]; linarith [ha.2, min_le_left δ₁ (ρ / 2)]
      have := hδ₁b hsd
      rw [Real.dist_eq, h0, sub_zero] at this
      rw [hus]; simpa using this
    obtain ⟨m, hm, hmper⟩ := hclosed u u' hu hu' hnear
    obtain ⟨n, hn⟩ := hmin ha.1.ne' _ hmper
    have hn0 : (n : ℝ) ≠ 0 := by
      rintro h; rw [h, zero_mul] at hn
      have : (0 : ℝ) < 2 * π * m := by positivity
      linarith
    refine ⟨(m : ℚ) / n, ?_⟩
    push_cast
    show (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) / (2 * π) = m / n
    rw [div_eq_div_iff (by positivity) hn0]
    linear_combination -hn
  -- continuity of `T` on `(0, δ)` (clamp `h'` to `[-ρ/2, ρ/2]`)
  have hTc : ContinuousOn T (Ioo 0 δ) := by
    set H : ℝ → ℝ := fun s => h' (max (-(ρ / 2)) (min (ρ / 2) s)) with hH
    have hHc : Continuous H := hh'c.comp_continuous (by fun_prop) fun s =>
      ⟨by linarith [le_max_left (-(ρ / 2)) (min (ρ / 2) s)],
        by linarith [max_le (by linarith : -(ρ / 2) ≤ ρ / 2) (min_le_left (ρ / 2) s)]⟩
    have hc : Continuous fun a => ∫ φ in (0 : ℝ)..2 * π, H (a * sin φ) / β :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun a φ => H (a * sin φ) / β)
        ((hHc.comp (continuous_fst.mul (continuous_sin.comp continuous_snd))).div_const β) _ _
    refine hc.continuousOn.congr fun a ha => ?_
    show (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) = ∫ φ in (0 : ℝ)..2 * π, H (a * sin φ) / β
    congr 1; funext φ
    have h1 : |a * sin φ| ≤ ρ / 2 := by
      rw [abs_mul, abs_of_pos ha.1]
      calc a * |sin φ| ≤ a * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one φ) ha.1.le
        _ ≤ ρ / 2 := by linarith [ha.2, min_le_right δ₁ (ρ / 2)]
    have h2 : max (-(ρ / 2)) (min (ρ / 2) (a * sin φ)) = a * sin φ := by
      rw [min_eq_right (le_of_abs_le h1), max_eq_right (neg_le_of_abs_le h1)]
    simp only [hH, h2]
  -- `T` is constant on `(0, δ)`
  have hhalf : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hconst : ∀ a ∈ Ioo 0 δ, T a = T (δ / 2) := by
    intro a ha
    have := const_of_rat_valued_Ioo' (g := fun a => T a / (2 * π))
      (hTc.div_const _) hrat ha hhalf
    have hpi : (2 * π) ≠ 0 := by positivity
    simpa [div_left_inj₀ hpi] using this
  -- the second-order expansion then forces `h₃ = 0`
  have hD := (period_integral_expansion hρ hh'c hT).mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  set c := β * T (δ / 2) with hc
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδpos
  have hD' : (fun a : ℝ => (c - 2 * π) - 3 * π * h₃ * a ^ 2) =o[𝓝[>] 0] fun a => a ^ 2 := by
    refine hD.congr' ?_ EventuallyEq.rfl
    filter_upwards [hev] with a ha
    have h1 : (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ)) = β * T a := by
      show _ = β * ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β
      rw [intervalIntegral.integral_div]; field_simp
    rw [h1, hconst a ha, hc]; ring
  have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hc0 : c - 2 * π = 0 := by
    have t1 := hD'.trans_tendsto hsq
    have t2 : Tendsto (fun a : ℝ => (c - 2 * π) - 3 * π * h₃ * a ^ 2) (𝓝[>] 0)
        (𝓝 ((c - 2 * π) - 3 * π * h₃ * 0)) := (tendsto_const_nhds.sub (hsq.const_mul _))
    rw [mul_zero, sub_zero] at t2
    exact tendsto_nhds_unique t2 t1
  have t3 := hD'.tendsto_div_nhds_zero
  have t4 : Tendsto (fun a : ℝ => ((c - 2 * π) - 3 * π * h₃ * a ^ 2) / a ^ 2) (𝓝[>] 0)
      (𝓝 (-(3 * π * h₃))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : a ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ha)
    rw [hc0, eq_div_iff ha']; ring
  have := tendsto_nhds_unique t4 t3
  have hpi : 3 * π ≠ 0 := by positivity
  have : 3 * π * h₃ = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hpi

/-- **Morse coordinate of the Binet effective potential (one-dimensional Morse lemma).** Let `J` be
`C⁴` near `1` with `J(1) = 1` and `J'(1) = 1 - β²`, `β > 0`, and `f(x) = J(1 + x) - 1 - x`. Then
there are `ρ > 0` and a coordinate `x = h(s)`, `h(0) = 0`, with `h'` continuous and positive on
`(-ρ, ρ)`, in which the effective potential `V(x) = -∫₀ˣ f` is exactly `β² s² / 2`; in derivative
form `f(h s) h'(s) = -β² s`. Moreover `h'` has a second-order Taylor expansion at `0`.
Construction: `V(x) = x² (β²/2) W(x)` with `W(x) = -(2/β²) ∫₀¹ (1 - t) f'(t x) dt` (`C³`,
`W(0) = 1`), `g(x) = x √W(x)`, `h = g⁻¹` by the inverse function theorem. -/
theorem morse_coordinate_exists {J : ℝ → ℝ} {β : ℝ} (hβ0 : 0 < β)
    (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1) (hJd : HasDerivAt J (1 - β ^ 2) 1) :
    ∃ ρ > 0, ∃ h h' : ℝ → ℝ, ∃ h₂ h₃ : ℝ, h 0 = 0 ∧
      (∀ s ∈ Ioo (-ρ) ρ, HasDerivAt h (h' s) s) ∧ ContinuousOn h' (Ioo (-ρ) ρ) ∧
      (∀ s ∈ Ioo (-ρ) ρ, 0 < h' s) ∧
      (∀ s ∈ Ioo (-ρ) ρ, (J (1 + h s) - 1 - h s) * h' s = -β ^ 2 * s) ∧
      (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) =o[𝓝 0] fun s => s ^ 2 := by
  -- the force `f` and its derivative near `0`
  set f : ℝ → ℝ := fun x => J (1 + x) - 1 - x with hf_def
  have hshift : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add 1
  have hf4 : ContDiffAt ℝ 4 f 0 := by
    have h1 : ContDiffAt ℝ 4 J (1 + 0) := by simpa using hJ4
    exact ((h1.comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const).sub contDiffAt_id
  have hf0 : f 0 = 0 := by simp [hf_def, hJ1]
  have hfd0 : HasDerivAt f (-β ^ 2) 0 := by
    have h1 : HasDerivAt J (1 - β ^ 2) (1 + 0) := by simpa using hJd
    have h2 : HasDerivAt (fun x => J (1 + x)) ((1 - β ^ 2) * 1) 0 :=
      HasDerivAt.comp (h := fun x : ℝ => 1 + x) 0 h1 hshift
    exact ((h2.sub_const 1).sub (hasDerivAt_id' (0 : ℝ))).congr_deriv (by ring)
  obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.eventually_nhds_iff.1 (hf4.eventually (by simp))
  set U := Ioo (-ε₀) ε₀ with hU
  have hmemU : ∀ x, x ∈ U ↔ |x| < ε₀ := fun x => by simp [hU, abs_lt]
  have h0U : (0 : ℝ) ∈ U := (hmemU 0).2 (by simpa using hε₀)
  have hfU : ContDiffOn ℝ 4 f U := fun x hx =>
    (hε₀b (by rw [Real.dist_eq, sub_zero]; exact (hmemU x).1 hx)).contDiffWithinAt
  set f' := deriv f with hf'_def
  have hf'U : ContDiffOn ℝ 3 f' U := hfU.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hfd : ∀ x ∈ U, HasDerivAt f (f' x) x := fun x hx =>
    ((hfU.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hf'0 : f' 0 = -β ^ 2 := hfd0.deriv
  have hfc : ContinuousOn f U := hfU.continuousOn
  have hf'c : ContinuousOn f' U := hf'U.continuousOn
  have htx : ∀ x ∈ U, ∀ t ∈ uIcc (0 : ℝ) 1, t * x ∈ U := by
    intro x hx t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [hmemU] at hx ⊢
    rw [abs_mul, abs_of_nonneg ht.1]
    calc t * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg x)
      _ < ε₀ := by rw [one_mul]; exact hx
  -- `w(x) = ∫₀¹ (1 - t) f'(t x) dt` is `C³` and `x² w(x) = ∫₀ˣ f`
  set w : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, (1 - t) * f' (t * x) with hw_def
  have hwU : ContDiffOn ℝ 3 w U := by
    have hc : ContDiffOn ℝ 3 (Function.uncurry fun x t => (1 - t) * f' (t * x))
        (U ×ˢ uIcc (0 : ℝ) 1) :=
      (contDiffOn_const.sub contDiffOn_snd).mul
        (hf'U.comp (contDiffOn_snd.mul contDiffOn_fst) fun p hp => htx p.1 hp.1 p.2 hp.2)
    exact ContDiffOn.parametric_intervalIntegral (n := 3) isOpen_Ioo hc
  have hw0 : w 0 = -β ^ 2 / 2 := by
    show ∫ t in (0 : ℝ)..1, (1 - t) * f' (t * 0) = _
    simp only [mul_zero, hf'0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -β ^ 2 * (t - t * t / 2)) (fun t _ => ?_)
      ((by fun_prop : Continuous fun t : ℝ => (1 - t) * -β ^ 2).intervalIntegrable _ _)]
    · ring
    · have := ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2)
        ).const_mul (-β ^ 2)
      convert this using 1; ring
  set Φ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, f y with hΦ_def
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  have hΦd : ∀ x ∈ U, HasDerivAt Φ (f x) x := by
    intro x hx
    have hsub : uIcc 0 x ⊆ U := ordConnected_Ioo.uIcc_subset h0U hx
    exact intervalIntegral.integral_hasDerivAt_right ((hfc.mono hsub).intervalIntegrable)
      (hfc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hfc.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hid : ∀ x ∈ U, x ^ 2 * w x = Φ x := by
    intro x hx
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => x * (1 - t) * f (t * x) + Φ (t * x))
        (x ^ 2 * ((1 - t) * f' (t * x))) t := by
      intro t ht
      have htU := htx x hx t ht
      have hl : HasDerivAt (fun t : ℝ => t * x) x t := by
        simpa using (hasDerivAt_id' t).mul_const x
      have h1 : HasDerivAt (fun t => f (t * x)) (f' (t * x) * x) t :=
        HasDerivAt.comp (h := fun t : ℝ => t * x) t (hfd _ htU) hl
      have h2 : HasDerivAt (fun t => Φ (t * x)) (f (t * x) * x) t :=
        HasDerivAt.comp (h := fun t : ℝ => t * x) t (hΦd _ htU) hl
      have h3 := (((hasDerivAt_const t x).mul ((hasDerivAt_const t (1 : ℝ)).sub
        (hasDerivAt_id' t))).mul h1).add h2
      convert h3 using 1
      simp only [Pi.mul_apply, Pi.sub_apply]
      ring
    have hcont : ContinuousOn (fun t => x ^ 2 * ((1 - t) * f' (t * x))) (uIcc 0 1) :=
      continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
        (hf'c.comp (continuousOn_id.mul continuousOn_const) fun t ht => htx x hx t ht))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at this
    rw [show w x = ∫ t in (0 : ℝ)..1, (1 - t) * f' (t * x) from rfl, this]
    simp [hf0, hΦ0]
  -- `g(x) = x √W(x)` with `W(0) = 1`
  set W : ℝ → ℝ := fun x => -(2 / β ^ 2) * w x with hW_def
  have hW0 : W 0 = 1 := by
    simp only [hW_def, hw0]; field_simp
  have hW3 : ContDiffAt ℝ 3 W 0 :=
    contDiffAt_const.mul (hwU.contDiffAt (isOpen_Ioo.mem_nhds h0U))
  have hWne : W 0 ≠ 0 := by rw [hW0]; norm_num
  set g : ℝ → ℝ := fun x => x * √(W x) with hg_def
  have hg3 : ContDiffAt ℝ 3 g 0 := contDiffAt_id.mul (hW3.sqrt hWne)
  have hgd : HasDerivAt g 1 0 := by
    have hs := ((hW3.sqrt hWne).differentiableAt (by norm_num)).hasDerivAt
    have := (hasDerivAt_id' (0 : ℝ)).mul hs
    convert this using 1; simp [hW0]
  have hgF : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    have := hgd.hasFDerivAt
    convert this using 1; ext; simp
  have hn3 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hg0 : g 0 = 0 := by simp [hg_def]
  -- the inverse `h = g⁻¹`
  obtain ⟨h, hh0, hh3, hright⟩ : ∃ h : ℝ → ℝ, h 0 = 0 ∧ ContDiffAt ℝ 3 h 0 ∧
      ∀ᶠ s in 𝓝 0, g (h s) = s := by
    refine ⟨hg3.localInverse hgF hn3, ?_, ?_, ?_⟩
    · have := hg3.localInverse_apply_image hgF hn3; rw [hg0] at this; exact this
    · have := hg3.to_localInverse hgF hn3; rw [hg0] at this; exact this
    · have := (hg3.hasStrictFDerivAt hgF hn3).eventually_right_inverse
      rw [hg0] at this; exact this
  have htend : Tendsto h (𝓝 0) (𝓝 0) := by
    have := hh3.continuousAt.tendsto; rwa [hh0] at this
  have hWev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < W x :=
    hW3.continuousAt.eventually (lt_mem_nhds (by rw [hW0]; norm_num : (0 : ℝ) < W 0))
  have hV : {x | x ∈ U ∧ 0 < W x} ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0U, hWev] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff.1
    ((hh3.eventually (by simp)).and (hright.and (htend.eventually hV)))
  have hI₁ : ∀ s ∈ Ioo (-ρ₁) ρ₁, dist s 0 < ρ₁ := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hs
  have hhU₁ : ContDiffOn ℝ 3 h (Ioo (-ρ₁) ρ₁) := fun s hs => (hb₁ (hI₁ s hs)).1.contDiffWithinAt
  have h0₁ : (0 : ℝ) ∈ Ioo (-ρ₁) ρ₁ := ⟨by linarith, hρ₁⟩
  have hhd₁ : ∀ s ∈ Ioo (-ρ₁) ρ₁, HasDerivAt h (deriv h s) s := fun s hs =>
    ((hb₁ (hI₁ s hs)).1.differentiableAt (by norm_num)).hasDerivAt
  have hdc : ContinuousOn (deriv h) (Ioo (-ρ₁) ρ₁) :=
    hhU₁.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  -- `h'(0) = 1` from `g (h s) = s`
  have hd0 : deriv h 0 = 1 := by
    have hg' : HasDerivAt g 1 (h 0) := by rw [hh0]; exact hgd
    have h1 := hg'.comp 0 (hhd₁ 0 h0₁)
    have h2 : HasDerivAt (g ∘ h) 1 0 := (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hright
    simpa using h1.unique h2
  obtain ⟨ρ₂, hρ₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    ((hdc.continuousAt (Ioo_mem_nhds (by linarith) hρ₁)).eventually
      (lt_mem_nhds (by rw [hd0]; norm_num : (0 : ℝ) < deriv h 0)))
  set ρ := min ρ₁ ρ₂ with hρ_def
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hsub : Ioo (-ρ) ρ ⊆ Ioo (-ρ₁) ρ₁ := Ioo_subset_Ioo (by simp [hρ_def]) (min_le_left _ _)
  have hI : ∀ s ∈ Ioo (-ρ) ρ, dist s 0 < ρ := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_lt]; exact hs
  have h0ρ : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ⟩
  -- the potential in the new coordinate: `Φ (h s) = -(β²/2) s²`
  have hkey : ∀ s ∈ Ioo (-ρ) ρ, Φ (h s) = -(β ^ 2 / 2) * s ^ 2 := by
    intro s hs
    obtain ⟨-, hgh, hU', hWpos⟩ := hb₁ (hI₁ s (hsub hs))
    have e2 : √(W (h s)) ^ 2 = W (h s) := Real.sq_sqrt hWpos.le
    have e4 : s ^ 2 = h s ^ 2 * W (h s) := by
      calc s ^ 2 = g (h s) ^ 2 := by rw [hgh]
        _ = h s ^ 2 * W (h s) := by simp only [hg_def]; rw [mul_pow, e2]
    rw [← hid _ hU', e4]
    simp only [hW_def]
    field_simp
  refine ⟨ρ, hρ, h, deriv h,
    iteratedDerivWithin 1 (deriv h) (Ioo (-ρ) ρ) 0 / 2,
    iteratedDerivWithin 2 (deriv h) (Ioo (-ρ) ρ) 0 / 6, hh0,
    fun s hs => hhd₁ s (hsub hs), hdc.mono hsub,
    fun s hs => hb₂ (lt_of_lt_of_le (hI s hs) (min_le_right _ _)), ?_, ?_⟩
  · intro s hs
    obtain ⟨-, -, hU', -⟩ := hb₁ (hI₁ s (hsub hs))
    have hL := (hΦd _ hU').comp s (hhd₁ s (hsub hs))
    have hR : HasDerivAt (fun s : ℝ => -(β ^ 2 / 2) * (s * s)) (-(β ^ 2 / 2) * (1 * s + s * 1)) s :=
      ((hasDerivAt_id' s).mul (hasDerivAt_id' s)).const_mul _
    have heq : (Φ ∘ h) =ᶠ[𝓝 s] fun s => -(β ^ 2 / 2) * (s * s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      rw [Function.comp_apply, hkey t ht]; ring
    have := hL.unique (hR.congr_of_eventuallyEq heq)
    show f (h s) * deriv h s = -β ^ 2 * s
    linear_combination this
  · have hd2 : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (deriv h) (Ioo (-ρ) ρ) :=
      (hhU₁.mono hsub).deriv_of_isOpen isOpen_Ioo (by norm_num)
    have ht := taylor_isLittleO (convex_Ioo _ _) h0ρ hd2
    rw [isOpen_Ioo.nhdsWithin_eq h0ρ] at ht
    refine ht.congr (fun x => ?_) (fun x => by simp)
    simp [taylor_within_apply, hd0]
    ring

/-- Taylor expansion at `1` to third order gives the derivative `J₁` at `1`. -/
private theorem hasDerivAt_of_taylor_three {J : ℝ → ℝ} {J₁ J₂ J₃ : ℝ} (hJ1 : J 1 = 1)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3) : HasDerivAt J J₁ 1 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 := hJ.trans (isLittleO_pow_id (by norm_num : 1 < 3))
  have h2 : (fun x : ℝ => J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3) =o[𝓝 0] fun x => x :=
    ((isLittleO_pow_id (by norm_num : 1 < 2)).const_mul_left _).add
      ((isLittleO_pow_id (by norm_num : 1 < 3)).const_mul_left _)
  refine (h1.add h2).congr (fun x => ?_) (fun _ => rfl)
  rw [hJ1, smul_eq_mul]; ring

/-- **Second Bertrand condition from closure of the true Binet orbits.** Let `J` be `C⁴` near the
circular orbit `u = 1` (`J(1) = 1`), with Taylor coefficients `J₁, J₂, J₃` at `1` and
`β² = 1 - J₁ > 0`. If every solution of Binet's equation `u'' + u = J(u)` (in the orbital angle)
that stays within `r > 0` of the circle is closed, i.e. periodic with period `2π m` for a positive
integer `m`, then `10 α₂² + 9 β² α₃ = 0` with `α₂ = J₂/2`, `α₃ = J₃/6`. -/
theorem bertrand_condition_of_orbit_closure {J : ℝ → ℝ} {J₁ J₂ J₃ β r : ℝ} (hβ0 : 0 < β)
    (hβ : β ^ 2 = 1 - J₁) (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3)
    (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6) = 0 := by
  have hJd : HasDerivAt J (1 - β ^ 2) 1 := by
    rw [hβ, sub_sub_cancel]; exact hasDerivAt_of_taylor_three hJ1 hJ
  obtain ⟨ρ, hρ, h, h', h₂, h₃, h0, hh, hh'c, hpos, hM, hT⟩ :=
    morse_coordinate_exists hβ0 hJ4 hJ1 hJd
  exact closure_condition_of_morse hβ0 hβ hJ hρ hh hh'c hpos h0 hM hT hr hclosed

/-- **Amplitude expansion of the true radial frequency (`hexp` derived).** Under the hypotheses on
`J` of `bertrand_condition_of_orbit_closure`, there are `ρ > 0` and, for each amplitude
`0 < |a| < ρ`, a solution `u` of Binet's equation with `|u - 1| ≤ 2|a|` whose periods are exactly
the integer multiples of `T(a)`, and the radial frequency `Ω(a) = 2π / T(a)` satisfies
`Ω(a) = β + ω₂ a² + o(a²)` with `24 β³ ω₂ = -(10 α₂² + 9 β² α₃)`, the Lindstedt–Poincaré value of
CM-11.8. (`a` is the amplitude in the Morse coordinate, `a² = 2E/β²` for orbit energy `E`.) -/
theorem binet_frequency_expansion {J : ℝ → ℝ} {J₁ J₂ J₃ β : ℝ} (hβ0 : 0 < β)
    (hβ : β ^ 2 = 1 - J₁) (hJ4 : ContDiffAt ℝ 4 J 1) (hJ1 : J 1 = 1)
    (hJ : (fun x => J (1 + x) - (1 + J₁ * x + J₂ / 2 * x ^ 2 + J₃ / 6 * x ^ 3)) =o[𝓝 0]
      fun x => x ^ 3) :
    ∃ ρ > 0, ∃ T : ℝ → ℝ,
      (∀ a, |a| < ρ → a ≠ 0 → ∃ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) ∧
        (∀ θ, HasDerivAt u' (J (u θ) - u θ) θ) ∧ (∀ θ, |u θ - 1| ≤ 2 * |a|) ∧
        Function.Periodic u (T a) ∧ (∀ P, Function.Periodic u P → ∃ n : ℤ, P = n * T a)) ∧
      Tendsto (fun a => (2 * π / T a
          - (β + -(10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6)) / (24 * β ^ 3) * a ^ 2)) / a ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
  have hJd : HasDerivAt J (1 - β ^ 2) 1 := by
    rw [hβ, sub_sub_cancel]; exact hasDerivAt_of_taylor_three hJ1 hJ
  obtain ⟨ρ₀, hρ₀, h, h', h₂, h₃, h0, hh, hh'c, hpos, hM, hT⟩ :=
    morse_coordinate_exists hβ0 hJ4 hJ1 hJd
  have hco := (morse_coordinate_coefficients hβ hJ hρ₀ hh h0 hM hT).2
  have h0mem : (0 : ℝ) ∈ Ioo (-ρ₀) ρ₀ := ⟨by linarith, hρ₀⟩
  -- shrink so that `h' < 2`, hence `|h s| ≤ 2 |s|`
  have hh'0 : h' 0 = 1 := by
    have := hT.tendsto_div_nhds_zero
    have h1 : Tendsto (fun s => (h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) / s ^ 2 * s ^ 2)
        (𝓝 0) (𝓝 0) := by
      simpa using this.mul ((continuous_pow 2).tendsto (0 : ℝ))
    have h2 : Tendsto (fun s => h' s - (1 + 2 * h₂ * s + 3 * h₃ * s ^ 2)) (𝓝 0)
        (𝓝 (h' 0 - (1 + 2 * h₂ * 0 + 3 * h₃ * 0 ^ 2))) :=
      ((hh'c.continuousAt (Ioo_mem_nhds (by linarith) hρ₀)).tendsto).sub
        ((by fun_prop : Continuous fun s : ℝ => 1 + 2 * h₂ * s + 3 * h₃ * s ^ 2).tendsto 0)
    have h3 := tendsto_nhds_unique h2 (hT.trans_tendsto
      (by simpa using (continuous_pow 2).tendsto (0 : ℝ) : Tendsto (fun s : ℝ => s ^ 2) (𝓝 0) (𝓝 0)))
    simp at h3; linarith
  obtain ⟨ρ₁, hρ₁, hb₁⟩ := Metric.eventually_nhds_iff.1
    ((hh'c.continuousAt (Ioo_mem_nhds (by linarith) hρ₀)).eventually
      (gt_mem_nhds (by rw [hh'0]; norm_num : h' 0 < 2)))
  set ρ := min ρ₀ ρ₁ with hρ_def
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hsub : Ioo (-ρ) ρ ⊆ Ioo (-ρ₀) ρ₀ := Ioo_subset_Ioo (by simp [hρ_def]) (min_le_left _ _)
  have hlt2 : ∀ s ∈ Ioo (-ρ) ρ, h' s < 2 := fun s hs => hb₁ (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_right ρ₀ ρ₁], by linarith [hs.2, min_le_right ρ₀ ρ₁]⟩)
  have hbound : ∀ s ∈ Ioo (-ρ) ρ, |h s| ≤ 2 * |s| := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := h) (f' := h') (C := 2)
      (s := Ioo (-ρ) ρ) (x := 0) (y := s)
      (fun t ht => (hh t (hsub ht)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_pos (hpos t (hsub ht))]; exact (hlt2 t ht).le)
      (convex_Ioo _ _) ⟨by linarith, hρ⟩ hs
    simpa [h0] using this
  refine ⟨ρ, hρ, fun a => ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β, ?_, ?_⟩
  · intro a ha ha0
    obtain ⟨u, u', hu, hu', hbd, hper, hmin⟩ :=
      binet_orbit_of_morse (ρ := ρ) hβ0 (fun s hs => hh s (hsub hs)) (hh'c.mono hsub)
        (fun s hs => hpos s (hsub hs)) (fun s hs => hM s (hsub hs)) ha
    refine ⟨u, u', hu, hu', fun θ => ?_, hper, hmin ha0⟩
    obtain ⟨s, hs, hus⟩ := hbd θ
    have hsI : s ∈ Ioo (-ρ) ρ := by
      have : |s| < ρ := lt_of_le_of_lt hs ha
      exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    rw [hus, add_sub_cancel_left]
    linarith [hbound s hsI]
  · -- expansion of `2π / T(a) = 2π β / P(a)`, `P(a) = 2π + 3π h₃ a² + E(a)`
    have hE := period_integral_expansion hρ₀ hh'c hT
    set P : ℝ → ℝ := fun a => ∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) with hP_def
    have hsq : Tendsto (fun a : ℝ => a ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    have hPt : Tendsto P (𝓝 0) (𝓝 (2 * π)) := by
      have h1 := (hE.trans_tendsto hsq).add
        ((by fun_prop : Continuous fun a : ℝ => 2 * π + 3 * π * h₃ * a ^ 2).tendsto 0)
      simp only [zero_add] at h1
      refine h1.congr (fun a => ?_) |>.trans_eq (by simp)
      ring
    have hPinv : (fun a => (P a)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (hPt.inv₀ (by positivity)).isBigO_one ℝ
    have hN : (fun a => -β * (P a - (2 * π + 3 * π * h₃ * a ^ 2))
        + 9 / 2 * π * β * h₃ ^ 2 * a ^ 4
        + 3 / 2 * β * h₃ * (a ^ 2 * (P a - (2 * π + 3 * π * h₃ * a ^ 2)))) =o[𝓝 0]
        fun a => a ^ 2 := by
      have hsqO : (fun a : ℝ => a ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) := hsq.isBigO_one ℝ
      refine ((hE.const_mul_left (-β)).add
        ((isLittleO_pow_pow (by norm_num : 2 < 4)).const_mul_left _)).add
        ((hsqO.mul_isLittleO hE).const_mul_left _ |>.congr_right fun a => one_mul _)
    have hPne : ∀ᶠ a in 𝓝 0, P a ≠ 0 := hPt.eventually_ne (by positivity)
    have hβne : β ≠ 0 := hβ0.ne'
    have hΩ : (fun a => 2 * π / (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β)
        - (β + -(10 * (J₂ / 2) ^ 2 + 9 * β ^ 2 * (J₃ / 6)) / (24 * β ^ 3) * a ^ 2))
        =o[𝓝 0] fun a => a ^ 2 := by
      refine ((hN.mul_isBigO hPinv).congr_right (g₂ := fun a : ℝ => a ^ 2)
        fun a => mul_one _).congr' ?_ EventuallyEq.rfl
      filter_upwards [hPne] with a ha
      have hT' : (∫ φ in (0 : ℝ)..2 * π, h' (a * sin φ) / β) = P a / β := by
        rw [intervalIntegral.integral_div]
      rw [hT', ← hco]
      field_simp
      ring
    exact hΩ.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds

/-- Third-order Taylor expansion of `u ↦ u ^ a` at `u = 1`. -/
private theorem rpow_taylor_three' (a : ℝ) :
    (fun x : ℝ => (1 + x) ^ a - (1 + a * x + a * (a - 1) / 2 * x ^ 2
      + a * (a - 1) * (a - 2) / 6 * x ^ 3)) =o[𝓝 0] fun x => x ^ 3 := by
  have hc : ContDiffOn ℝ ((3 : ℕ) : WithTop ℕ∞) (fun u : ℝ => u ^ a) (Set.Ioi 0) :=
    fun u hu => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hu)).contDiffWithinAt
  have ht := taylor_isLittleO (convex_Ioi 0) (Set.mem_Ioi.2 one_pos) hc
  rw [isOpen_Ioi.nhdsWithin_eq (Set.mem_Ioi.2 one_pos)] at ht
  have hk : Tendsto (fun x : ℝ => 1 + x) (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add (1 : ℝ)
  have hcoef : ∀ k : ℕ, iteratedDerivWithin k (fun u : ℝ => u ^ a) (Set.Ioi 0) 1 =
      (descPochhammer ℝ k).eval a := by
    intro k
    rw [iteratedDerivWithin_of_isOpen_eq_iterate isOpen_Ioi (Set.mem_Ioi.2 one_pos),
      Real.iter_deriv_rpow_const]
    simp
  refine (ht.comp_tendsto hk).congr (fun x => ?_) (fun x => ?_)
  · simp only [Function.comp, taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      hcoef, smul_eq_mul]
    simp [descPochhammer_succ_right]
    ring
  · simp

/-- **Bertrand exponents from closure of the true orbits (power law).** For `F = k r ^ p` with
`p + 3 > 0` the normalized Binet equation is `u'' + u = u ^ (-p - 2)`. If every solution that stays
within `r > 0` of the circular orbit `u = 1` is closed, then `p = -2` or `p = 1`. -/
theorem bertrand_exponent_of_orbit_closure {p r : ℝ} (hp : 0 < p + 3) (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (u θ ^ (-p - 2) - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    p = -2 ∨ p = 1 := by
  have hβ0 : 0 < √(p + 3) := Real.sqrt_pos.2 hp
  have hβ2 : √(p + 3) ^ 2 = p + 3 := Real.sq_sqrt hp.le
  have hcond := bertrand_condition_of_orbit_closure (J := fun u => u ^ (-p - 2))
    (J₁ := -p - 2) (J₂ := (-p - 2) * (-p - 2 - 1)) (J₃ := (-p - 2) * (-p - 2 - 1) * (-p - 2 - 2))
    hβ0 (by rw [hβ2]; ring) (Real.contDiffAt_rpow_const_of_ne one_ne_zero) (Real.one_rpow _)
    (rpow_taylor_three' _) hr hclosed
  rw [hβ2] at hcond
  have hprod : (p + 3) ^ 2 * ((p + 2) * (p - 1)) = 0 := by linear_combination hcond
  have hp3 : (p + 3) ^ 2 ≠ 0 := by positivity
  rcases mul_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left hp3) with h | h
  · left; linarith
  · right; linarith

/-- **Bertrand's theorem from closure of the true near-circular orbits.** As
`bertrand_of_near_circular_closure` (CM-11.7) and `bertrand_of_amplitude_closure` (CM-11.13), but
the isochrony / amplitude-expansion inputs are replaced by closure of the true orbits about the
circular orbit of radius `1`: with `c F(1) = 1`, every solution of the normalized Binet equation
`u'' + u = c F(1/u) / u²` staying within `r > 0` of `u = 1` is periodic in the orbital angle with
period `2π m`, `m` a positive integer. Then `F = k / r²` or `F = k r`. -/
theorem bertrand_of_orbit_closure {F F' : ℝ → ℝ} {c r : ℝ}
    (hF : ∀ r, 0 < r → 0 < F r)
    (hderiv : ∀ r, 0 < r → HasDerivAt F (F' r) r)
    (hcont : ContinuousOn F' (Set.Ioi 0))
    (hstable : ∀ r, 0 < r → 0 < 3 + r * F' r / F r)
    (hclose : ∀ r, 0 < r →
      ∃ q : ℚ, Real.pi / Real.sqrt (3 + r * F' r / F r) = q * Real.pi)
    (hcirc : c * F 1 = 1) (hr : 0 < r)
    (hclosed : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (c * F (u θ)⁻¹ * ((u θ)⁻¹) ^ 2 - u θ) θ) → (∀ θ, |u θ - 1| < r) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m)) :
    ∃ k : ℝ, 0 < k ∧
      ((∀ r : ℝ, 0 < r → F r = k / r ^ (2 : ℕ)) ∨ (∀ r : ℝ, 0 < r → F r = k * r)) := by
  obtain ⟨p, hp3, hd⟩ :=
    constant_log_slope_of_near_circular_closure hF hderiv hcont hstable hclose
  obtain ⟨k, hk, hpow⟩ := central_force_power_law_of_constant_slope hF hd
  have hck : c * k = 1 := by simpa [hpow 1 one_pos] using hcirc
  have hJ : ∀ u : ℝ, 0 < u → c * F u⁻¹ * (u⁻¹) ^ 2 = u ^ (-p - 2) := by
    intro u hu
    rw [hpow u⁻¹ (inv_pos.mpr hu), Real.inv_rpow hu.le,
      show (-p - 2) = -p + (-2 : ℝ) by ring, Real.rpow_add hu, Real.rpow_neg hu.le,
      Real.rpow_neg hu.le, Real.rpow_two, inv_pow]
    linear_combination ((u ^ p)⁻¹ * (u ^ 2)⁻¹) * hck
  have hclosed' : ∀ u u' : ℝ → ℝ, (∀ θ, HasDerivAt u (u' θ) θ) →
      (∀ θ, HasDerivAt u' (u θ ^ (-p - 2) - u θ) θ) → (∀ θ, |u θ - 1| < min r 1) →
      ∃ m : ℕ, 0 < m ∧ Function.Periodic u (2 * π * m) := by
    intro u u' hu hu' hnear
    refine hclosed u u' hu (fun θ => ?_) fun θ => lt_of_lt_of_le (hnear θ) (min_le_left _ _)
    have hpos : 0 < u θ := by
      have h1 := (abs_lt.1 (hnear θ)).1
      have h2 := min_le_right r 1
      linarith
    rw [hJ _ hpos]; exact hu' θ
  rcases bertrand_exponent_of_orbit_closure hp3 (lt_min hr one_pos) hclosed' with h2 | h1
  · refine ⟨k, hk, Or.inl fun r hr => ?_⟩
    rw [hpow r hr, h2, Real.rpow_neg hr.le, Real.rpow_two, div_eq_mul_inv]
  · refine ⟨k, hk, Or.inr fun r hr => ?_⟩
    rw [hpow r hr, h1, Real.rpow_one]

end Coelestis.ClassicalMechanics
