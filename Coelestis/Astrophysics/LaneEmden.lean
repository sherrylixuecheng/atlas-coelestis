import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

/-!
# AC-01 · Lane–Emden equation and its exact solutions (n = 0, 1, 5)

A polytropic star has pressure `P = K ρ^(1 + 1/n)`. Writing the density as `ρ = ρ_c θ^n` and the
radius as `r = a ξ`, Newtonian hydrostatic equilibrium plus the Poisson equation reduce to the
dimensionless **Lane–Emden equation**

  `θ'' + (2/ξ) θ' + θ^n = 0` for `ξ > 0`,  with `θ(0) = 1`, `θ'(0) = 0`,

equivalently `(1/ξ²)(ξ² θ')' = −θ^n`. This entry assumes the equation. AC-13.5 uses a
Lane–Emden solution to construct hydrostatic profiles. The derivation of the equation from
hydrostatic equilibrium and a polytropic equation of state remains outside the formalization.

`IsLaneEmdenSolution n θ` says: `θ(0) = 1`, `θ` has derivative `0` at `ξ = 0`, and on `ξ > 0`
`θ` is differentiable and its derivative `θ'` has derivative `−(2/ξ) θ' − θ^n`. The index `n` is a
natural number and `θ^n` is the natural power.

Exact solutions verified here:
* `n = 0`: `θ₀(ξ) = 1 − ξ²/6`, first zero `ξ₁ = √6`, and `−ξ₁² θ₀'(ξ₁) = 2√6`.
* `n = 1`: `θ₁ = Real.sinc` (`sin ξ / ξ`, value `1` at `0`), first positive zero `ξ₁ = π`,
  and `−ξ₁² θ₁'(ξ₁) = π`.
* `n = 5`: `θ₅(ξ) = (1 + ξ²/3)^(−1/2)` (real power), positive for every `ξ`, so the `n = 5`
  polytrope has no surface (infinite radius).

The quantity `−ξ₁² θ'(ξ₁)` is the dimensionless mass. The physical mass is
`M = 4π a³ ρ_c (−ξ₁² θ'(ξ₁))` in the polytropic model (AC-08.1).
Proof sketch: explicit derivatives (`HasDerivAt` calculus), with the derivative of `sinc` at `0`
from the bound `|sin h − h| ≤ |h|³` near `0`.

Existence and uniqueness for other `n` at the singular origin, numerical first zeros,
non-integer indices and the isothermal sphere are outside the scope. AC-08 treats mass and radius
relations.

Vendored stoodfast `Stoodfast.Fields.Astrophysics.laneEmden1_solves` checks the `n = 1`
equation for `sin ξ / ξ` on `ξ > 0` only; here the solution is extended to `ξ = 0` with
`Real.sinc` and the initial conditions are proved.
-/

namespace Coelestis.Astrophysics

open Real Filter Topology

/-- `θ` solves the Lane–Emden equation of index `n` with the regular centre conditions
`θ(0) = 1`, `θ'(0) = 0`: on `ξ > 0`, `θ'' = −(2/ξ) θ' − θ^n`. -/
def IsLaneEmdenSolution (n : ℕ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = 1 ∧ HasDerivAt θ 0 0 ∧
    ∀ ξ : ℝ, 0 < ξ → DifferentiableAt ℝ θ ξ ∧
      HasDerivAt (deriv θ) (-(2 / ξ * deriv θ ξ) - θ ξ ^ n) ξ

/-- The `n = 0` solution `θ₀(ξ) = 1 − ξ²/6`. -/
noncomputable def laneEmden0 (ξ : ℝ) : ℝ := 1 - ξ ^ 2 / 6

/-- The `n = 5` solution `θ₅(ξ) = (1 + ξ²/3)^(−1/2)`. -/
noncomputable def laneEmden5 (ξ : ℝ) : ℝ := (1 + ξ ^ 2 / 3) ^ (-(1 / 2 : ℝ))

/-- AC-01.1 (equation form): a solution satisfies `θ'' + (2/ξ) θ' + θ^n = 0` for `ξ > 0`. -/
theorem IsLaneEmdenSolution.ode {n : ℕ} {θ : ℝ → ℝ} (hθ : IsLaneEmdenSolution n θ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (deriv θ) ξ + 2 / ξ * deriv θ ξ + θ ξ ^ n = 0 := by
  rw [((hθ.2.2 ξ hξ).2).deriv]
  ring

/-- AC-01.2 (divergence form): `(ξ² θ')' = −ξ² θ^n` for `ξ > 0`. -/
theorem IsLaneEmdenSolution.divergence_form {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun x => x ^ 2 * deriv θ x) (-(ξ ^ 2 * θ ξ ^ n)) ξ := by
  have h := (hasDerivAt_pow 2 ξ).mul (hθ.2.2 ξ hξ).2
  refine h.congr_deriv ?_
  field_simp
  ring

/-- AC-01.3: `θ₀(ξ) = 1 − ξ²/6` solves the Lane–Emden equation of index `0`. -/
theorem laneEmden0_isSolution : IsLaneEmdenSolution 0 laneEmden0 := by
  have hd : ∀ x : ℝ, HasDerivAt laneEmden0 (-(x / 3)) x := by
    intro x
    have h := ((hasDerivAt_pow 2 x).div_const 6).const_sub 1
    refine h.congr_deriv ?_
    push_cast
    ring
  have hderiv : deriv laneEmden0 = fun x => -(x / 3) := funext fun x => (hd x).deriv
  refine ⟨by simp [laneEmden0], by simpa using hd 0, fun ξ hξ => ⟨(hd ξ).differentiableAt, ?_⟩⟩
  rw [hderiv]
  have h := ((hasDerivAt_id ξ).div_const 3).neg
  refine h.congr_deriv ?_
  field_simp
  ring

/-- AC-01.4: `θ₀` is positive on `[0, √6)` and vanishes at `√6`; the surface mass quantity
`−ξ₁² θ₀'(ξ₁)` equals `2√6`. -/
theorem laneEmden0_surface :
    laneEmden0 (√6) = 0 ∧ (∀ ξ : ℝ, 0 ≤ ξ → ξ < √6 → 0 < laneEmden0 ξ) ∧
      -(√6 ^ 2 * deriv laneEmden0 (√6)) = 2 * √6 := by
  have hd : ∀ x : ℝ, HasDerivAt laneEmden0 (-(x / 3)) x := by
    intro x
    have h := ((hasDerivAt_pow 2 x).div_const 6).const_sub 1
    refine h.congr_deriv ?_
    push_cast
    ring
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [laneEmden0, h6]
  · intro ξ hξ0 hξ
    have : ξ ^ 2 < 6 := by
      have := pow_lt_pow_left₀ hξ hξ0 (two_ne_zero)
      rwa [h6] at this
    unfold laneEmden0
    linarith
  · rw [(hd _).deriv, h6]
    ring

/-- The derivative of `sinc` at `0` is `0`. -/
private lemma hasDerivAt_sinc_zero : HasDerivAt sinc 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ => sinc (0 + h) - sinc 0 - h • (0 : ℝ)) =O[𝓝 0] fun h => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 one_pos
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, sinc_zero, smul_zero, sub_zero, Real.norm_eq_abs, one_mul]
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    rw [sinc_of_ne_zero h0]
    have hb := Real.sin_bound hh.le
    have habs : 0 < |h| := abs_pos.2 h0
    have e : sin h / h - 1 = (sin h - (h - h ^ 3 / 6)) / h - h ^ 2 / 6 := by
      field_simp
      ring
    rw [e]
    calc |(sin h - (h - h ^ 3 / 6)) / h - h ^ 2 / 6|
        ≤ |(sin h - (h - h ^ 3 / 6)) / h| + |h ^ 2 / 6| := abs_sub _ _
      _ = |sin h - (h - h ^ 3 / 6)| / |h| + |h| ^ 2 / 6 := by
          rw [abs_div, abs_div, abs_pow]; norm_num
      _ ≤ |h| ^ 5 / 100 / |h| + |h| ^ 2 / 6 := by gcongr
      _ = |h| ^ 2 * (|h| ^ 2 / 100) + |h| ^ 2 / 6 := by
          field_simp
      _ ≤ |h| ^ 2 := by
          have : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
          nlinarith [sq_nonneg |h|]
      _ = |h ^ 2| := (abs_pow h 2).symm
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

/-- Derivative of `sinc` away from `0`. -/
private lemma hasDerivAt_sinc_of_ne {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt sinc ((x * cos x - sin x) / x ^ 2) x := by
  have h := (hasDerivAt_sin x).div (hasDerivAt_id x) hx
  have heq : (fun y => sin y / id y) =ᶠ[𝓝 x] sinc := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [sinc_of_ne_zero hy]
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  simp only [id]
  ring

/-- AC-01.5: `θ₁ = sinc` solves the Lane–Emden equation of index `1`. -/
theorem sinc_isLaneEmdenSolution : IsLaneEmdenSolution 1 sinc := by
  refine ⟨sinc_zero, hasDerivAt_sinc_zero, fun ξ hξ => ⟨(hasDerivAt_sinc_of_ne hξ.ne').differentiableAt, ?_⟩⟩
  have hξ' := hξ.ne'
  have heq : (fun x => (x * cos x - sin x) / x ^ 2) =ᶠ[𝓝 ξ] deriv sinc := by
    filter_upwards [isOpen_ne.mem_nhds hξ'] with y hy
    exact (hasDerivAt_sinc_of_ne hy).deriv.symm
  have h1 : HasDerivAt (fun x => x * cos x - sin x) (cos ξ - ξ * sin ξ - cos ξ) ξ := by
    have := ((hasDerivAt_id ξ).mul (hasDerivAt_cos ξ)).sub (hasDerivAt_sin ξ)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have h := h1.div (hasDerivAt_pow 2 ξ) (pow_ne_zero 2 hξ')
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [(hasDerivAt_sinc_of_ne hξ').deriv, sinc_of_ne_zero hξ']
  field_simp
  ring

/-- AC-01.6: `sinc` is positive on `[0, π)` and vanishes at `π` (its first positive zero); the
surface mass quantity `−ξ₁² θ₁'(ξ₁)` equals `π`. -/
theorem sinc_surface :
    sinc π = 0 ∧ (∀ ξ : ℝ, 0 ≤ ξ → ξ < π → 0 < sinc ξ) ∧
      -(π ^ 2 * deriv sinc π) = π := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sinc_of_ne_zero pi_ne_zero]
  · intro ξ hξ0 hξ
    exact sinc_pos (by rw [abs_of_nonneg hξ0]; exact hξ)
  · rw [(hasDerivAt_sinc_of_ne pi_ne_zero).deriv]
    simp only [cos_pi, sin_pi]
    field_simp
    ring

/-- Derivative of `θ₅`. -/
private lemma hasDerivAt_laneEmden5 (x : ℝ) :
    HasDerivAt laneEmden5 (-(x / 3) * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ))) x := by
  have hu : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 3) (2 * x / 3) x := by
    have := ((hasDerivAt_pow 2 x).div_const 3).const_add 1
    refine this.congr_deriv ?_
    push_cast
    ring
  have hpos : 0 < 1 + x ^ 2 / 3 := by positivity
  have h := hu.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  refine h.congr_deriv ?_
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]
  ring

/-- AC-01.7: `θ₅(ξ) = (1 + ξ²/3)^(−1/2)` solves the Lane–Emden equation of index `5`. -/
theorem laneEmden5_isSolution : IsLaneEmdenSolution 5 laneEmden5 := by
  have hderiv : deriv laneEmden5 = fun x => -(x / 3) * (1 + x ^ 2 / 3) ^ (-(3 / 2 : ℝ)) :=
    funext fun x => (hasDerivAt_laneEmden5 x).deriv
  refine ⟨by simp [laneEmden5], by simpa using hasDerivAt_laneEmden5 0,
    fun ξ hξ => ⟨(hasDerivAt_laneEmden5 ξ).differentiableAt, ?_⟩⟩
  rw [hderiv]
  set u : ℝ := 1 + ξ ^ 2 / 3 with hu_def
  have hpos : 0 < u := by positivity
  have hu : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 3) (2 * ξ / 3) ξ := by
    have := ((hasDerivAt_pow 2 ξ).div_const 3).const_add 1
    refine this.congr_deriv ?_
    push_cast
    ring
  have hr := hu.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')
  have h := ((hasDerivAt_id ξ).div_const 3).neg.mul hr
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, id]
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num]
  have h5 : laneEmden5 ξ ^ 5 = u ^ (-(5 / 2 : ℝ)) := by
    rw [laneEmden5, ← hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  have h32 : u ^ (-(3 / 2 : ℝ)) = u ^ (-(5 / 2 : ℝ)) * u := by
    rw [← Real.rpow_add_one hpos.ne']
    norm_num
  rw [h5, h32, ← hu_def]
  field_simp
  rw [hu_def]
  ring

/-- AC-01.8: `θ₅` is positive for every `ξ`: the `n = 5` polytrope has no surface. -/
theorem laneEmden5_pos (ξ : ℝ) : 0 < laneEmden5 ξ := by
  unfold laneEmden5
  positivity

end Coelestis.Astrophysics
