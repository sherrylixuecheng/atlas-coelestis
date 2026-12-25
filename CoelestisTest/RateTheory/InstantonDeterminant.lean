import Coelestis.RateTheory.InstantonDeterminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the discrete Gel'fand–Yaglom theorem and the collective coordinate (RT-13)

* Known answer: the free two-bead Dirichlet matrix with `m = Δτ = 1` is `[[2, −1], [−1, 2]]`,
  determinant `3`, both by direct computation and by `free_jacobi_det`.
* Known answer (classical): for `m = 1`, `W ≡ 1` the Jacobi solution is `sinh`, so
  `det(−d² + 1)/det(−d²) → sinh L / L`.
* Non-vacuity of the collective-coordinate theorems for the parabola barrier `1 − x²/2`
  (`m = 1`, `E = 1/2`) with the bounce `−cos`: the factor is `2π √(π/(2πħ))`.
-/

set_option autoImplicit false

open Set Real Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

example : (jacobiMatrix 2 1 1 (fun _ => 0)).det = 3 := by
  rw [Matrix.det_fin_two]
  simp [jacobiMatrix, tridiag]
  norm_num

example : (jacobiMatrix 2 1 1 (fun _ => 0)).det = 3 := by
  rw [free_jacobi_det 1 1 one_ne_zero one_ne_zero 2]
  norm_num

example (Δ m : ℝ) : gyScheme Δ m (fun _ => 0) 5 = 5 * Δ := by
  rw [gyScheme_free]; norm_num

/-- Known answer: `det(−d² + 1)/det(−d²) → sinh L / L`. -/
theorem gelfand_yaglom_sinh (L : ℝ) (hL : 0 < L) :
    Tendsto (fun N : ℕ => (jacobiMatrix N 1 (L / (N + 1)) (fun _ => 1)).det /
      (jacobiMatrix N 1 (L / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (Real.sinh L / L)) :=
  gelfand_yaglom 1 L (fun _ => 1) Real.sinh Real.cosh one_pos hL continuous_const
    Real.hasDerivAt_sinh (fun t => by simpa using Real.hasDerivAt_cosh t) Real.sinh_zero
    Real.cosh_zero

/-- Inverted-parabola barrier `V(x) = 1 − x²/2`. -/
noncomputable def parabolaV : ℝ → ℝ := fun x => 1 - x ^ 2 / 2

theorem parabolaV_hasDerivAt (x : ℝ) : HasDerivAt parabolaV (-x) x := by
  have hBase := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
  unfold parabolaV
  convert hBase using 1
  norm_num

theorem deriv_parabolaV : deriv parabolaV = fun x => -x :=
  funext fun x => (parabolaV_hasDerivAt x).deriv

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

theorem parabola_wkb_value : wkbBarrierIntegral 1 (1 / 2) parabolaV (-1) 1 = π / 2 := by
  unfold wkbBarrierIntegral parabolaV
  rw [← integral_sqrt_one_sub_sq]
  congr 1
  funext x
  congr 1
  ring

/-- Known answer: `∫_0^{2π} q̇² = S₀ = π` for the bounce `−cos`. -/
theorem parabola_zero_mode_norm :
    1 * ∫ τ in (0 : ℝ)..2 * π, deriv (fun τ => -Real.cos τ) τ ^ 2 = π := by
  rw [bounce_velocity_sq_integral 1 (1 / 2) (-1) 1 π parabolaV _ Real.sin one_pos pi_pos
    (fun x => (parabolaV_hasDerivAt x).differentiableAt) (by norm_num [parabolaV]) cos_isBounce,
    parabola_wkb_value]
  ring

/-- Known answer: the collective-coordinate factor of the parabola bounce is
`2π √(π/(2πħ))`. -/
theorem parabola_collective_coordinate (ħ : ℝ) (hħ : 0 < ħ) :
    ∫ τ₀ in (0 : ℝ)..2 * π, Real.sqrt (1 / (2 * Real.pi * ħ)) *
      Real.sqrt (∫ τ in (0 : ℝ)..2 * π,
        deriv (fun σ => periodicContinuation (2 * π) (by positivity)
          (fun τ => -Real.cos τ) (σ + τ₀)) τ ^ 2) =
      2 * π * Real.sqrt (π / (2 * Real.pi * ħ)) := by
  rw [collective_coordinate_factor 1 (1 / 2) (-1) 1 π ħ parabolaV _ Real.sin one_pos pi_pos hħ
    (fun x => (parabolaV_hasDerivAt x).differentiableAt) (by norm_num [parabolaV]) cos_isBounce,
    parabola_wkb_value]
  ring_nf

end CoelestisTest.RateTheory
