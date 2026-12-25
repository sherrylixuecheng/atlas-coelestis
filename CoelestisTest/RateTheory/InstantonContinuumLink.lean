import Coelestis.RateTheory.InstantonContinuumLink
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the continuum link, zero mode and uniqueness of the bounce (RT-13)

Barrier `V(x) = 1 − x²/2`, `m = 1`, `E = 1/2`, turning points `∓1`.

* Known answer: `q(τ) = −cos τ`, `q̇ = sin τ` is a bounce with half-period `π`; by
  `bounce_unique` every bounce of this barrier has half-period `π` and equals `−cos` on
  `[0, 2π]`.
* Known answer: the ring-polymer action of the sampled bounce tends to `π`.
* Zero mode: the velocity `sin` is a nonzero Jacobi field (`V'' = −1`); the cyclic bead shift
  leaves the action of a two-bead ring unchanged.
-/

set_option autoImplicit false

open Set Real Filter Topology

namespace CoelestisTest.RateTheory.ContinuumLink

open Coelestis.RateTheory

/-- Inverted-parabola barrier `V(x) = 1 − x²/2`. -/
noncomputable def parabolaV : ℝ → ℝ := fun x => 1 - x ^ 2 / 2

theorem parabolaV_hasDerivAt (x : ℝ) : HasDerivAt parabolaV (-x) x := by
  have hBase := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
  unfold parabolaV
  convert hBase using 1
  norm_num

theorem deriv_parabolaV : deriv parabolaV = fun x => -x :=
  funext fun x => (parabolaV_hasDerivAt x).deriv

theorem parabolaV_diff : Differentiable ℝ parabolaV :=
  fun x => (parabolaV_hasDerivAt x).differentiableAt

theorem parabolaV_inside : ∀ x ∈ Ioo (-1 : ℝ) 1, (1 / 2 : ℝ) < parabolaV x := fun x hx => by
  simp only [parabolaV]
  have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  linarith

/-- Known answer: `−cos` is a bounce of half-period `π`. -/
theorem cos_isBounce : IsBounce 1 parabolaV (-1) 1 π (fun τ => -Real.cos τ) Real.sin := by
  refine ⟨fun τ _ => ⟨?_, ?_⟩, by fun_prop, by fun_prop, by simp, by simp, by simp,
    by simp, fun τ hτ => Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 hτ.2, fun τ hτ => ?_⟩
  · convert (Real.hasDerivAt_cos τ).neg using 1
    simp
  · rw [deriv_parabolaV]
    simpa using Real.hasDerivAt_sin τ
  · have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := τ - π) (by linarith [hτ.1])
      (by linarith [hτ.2])
    rw [Real.sin_sub_pi] at h
    linarith

/-- Known answer from uniqueness: every bounce of the parabola barrier has half-period `π` and
is `−cos` on `[0, 2π]`. -/
theorem parabola_bounce_unique (T : ℝ) (q q' : ℝ → ℝ) (hT : 0 < T)
    (hB : IsBounce 1 parabolaV (-1) 1 T q q') :
    T = π ∧ ∀ τ ∈ Icc 0 (2 * T), q τ = -Real.cos τ ∧ q' τ = Real.sin τ := by
  obtain ⟨-, hTT, hEq⟩ := bounce_unique 1 (1 / 2) (-1) 1 T π parabolaV q q'
    (fun τ => -Real.cos τ) Real.sin one_pos (by norm_num) hT pi_pos parabolaV_diff
    (by norm_num [parabolaV]) (by norm_num [parabolaV]) parabolaV_inside
    (by rw [deriv_parabolaV]; norm_num) (by rw [deriv_parabolaV]; norm_num) hB cos_isBounce
  exact ⟨hTT, hEq⟩

theorem parabola_wkb_value : wkbBarrierIntegral 1 (1 / 2) parabolaV (-1) 1 = π / 2 := by
  unfold wkbBarrierIntegral parabolaV
  rw [← integral_sqrt_one_sub_sq]
  congr 1
  funext x
  congr 1
  ring

/-- Known answer: the ring-polymer action of the sampled bounce `−cos` tends to `π`. -/
theorem parabola_ringPolymer_limit :
    Tendsto (fun N : ℕ => ringPolymerAction (N + 1) 1 (2 * π / (N + 1))
      (fun x => parabolaV x - 1 / 2) (sampledPath N (2 * π) (fun τ => -Real.cos τ)))
      atTop (𝓝 π) := by
  have h := bounce_ringPolymerAction_tendsto 1 (1 / 2) (-1) 1 π parabolaV
    (fun τ => -Real.cos τ) Real.sin one_pos pi_pos parabolaV_diff (by norm_num [parabolaV])
    cos_isBounce
  rw [parabola_wkb_value] at h
  convert h using 2
  ring

/-- Zero mode: the velocity `sin` of the bounce solves the Jacobi equation with `V'' = −1`
and does not vanish identically on `(0, π)`. -/
theorem parabola_zero_mode :
    (∀ τ ∈ Ioo 0 (2 * π), HasDerivAt Real.sin (deriv parabolaV (-Real.cos τ) / 1) τ ∧
      HasDerivAt (fun σ => deriv parabolaV (-Real.cos σ) / 1) (-1 * Real.sin τ / 1) τ) ∧
    ∃ τ ∈ Ioo 0 π, Real.sin τ ≠ 0 := by
  refine ⟨bounce_velocity_jacobi 1 (-1) 1 π parabolaV (fun _ => -1) (fun τ => -Real.cos τ)
    Real.sin (fun x => ?_) cos_isBounce, bounce_velocity_ne_zero 1 (-1) 1 π parabolaV
    (fun τ => -Real.cos τ) Real.sin (by norm_num) pi_pos cos_isBounce⟩
  rw [deriv_parabolaV]
  exact (hasDerivAt_id x).neg

/-- Known answer: the two-bead ring with `V = x²` has the same action after the bead swap. -/
example (m Δτ : ℝ) :
    ringPolymerAction 2 m Δτ (fun x => x ^ 2) (fun k => ![1, 3] (k + 1)) =
      ringPolymerAction 2 m Δτ (fun x => x ^ 2) ![1, 3] :=
  ringPolymerAction_shift 2 m Δτ _ ![1, 3] 1

/-- Known answer: continuum time-shift invariance for the `2π`-periodic path `cos`. -/
example (c : ℝ) :
    euclideanActionFrom 1 0 (fun x => x ^ 2) (fun τ => Real.cos (τ + c)) 0 (2 * π) =
      euclideanActionFrom 1 0 (fun x => x ^ 2) Real.cos 0 (2 * π) :=
  euclideanAction_time_shift 1 0 (2 * π) c _ _ Real.cos_periodic

end CoelestisTest.RateTheory.ContinuumLink
