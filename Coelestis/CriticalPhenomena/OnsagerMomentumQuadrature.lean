import Coelestis.CriticalPhenomena.OnsagerIsingLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# CP-35 · Uniform midpoint error for the Onsager dispersion

Write the dispersion as twice arsinh of the Euclidean norm of a constant
mass coordinate and sin(πt). The norm and arsinh are 1-Lipschitz, and the
sin term is π-Lipschitz. This avoids differentiating arcosh at its endpoint
and gives a 2π bound even at critical coupling. A uniform midpoint sum
then approximates the dispersion integral with error at most π/N.

The transfer spectrum is supplied, as in the conditional pressure limit.
Its per-site pressure inherits half the dispersion quadrature error.
Catalogue id: CP-35. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Set MeasureTheory

/-- The dispersion is uniformly Lipschitz in momentum, including at the critical coupling. -/
theorem onsager_dispersion_momentum_lipschitz {K : ℝ} (hK : 0 < K) (t u : ℝ) :
    |onsagerDispersion K t - onsagerDispersion K u| ≤
      2 * Real.pi * |t - u| := by
  let s := Real.sinh (2 * K)
  let c := (s - 1) ^ 2 / (2 * s)
  let z (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.sqrt c, Real.sin (Real.pi * r)]
  have hs : 0 < s := Real.sinh_pos_iff.mpr (by positivity)
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by positivity)
  have hC : 2 + 2 * c = s + 1 / s := by
    dsimp [c]
    field_simp [hs.ne'] <;> ring
  have hNorm (r : ℝ) : ‖z r‖ ^ 2 = c + Real.sin (Real.pi * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (Real.sqrt c) ^ 2 + Real.sin (Real.pi * r) ^ 2 = _
    rw [Real.sq_sqrt hc]
  have hRepr (r : ℝ) : onsagerDispersion K r = 2 * Real.arsinh ‖z r‖ := by
    unfold onsagerDispersion
    change Real.arcosh (s + 1 / s - Real.cos (2 * Real.pi * r)) = _
    have hArg : s + 1 / s - Real.cos (2 * Real.pi * r) =
        Real.cosh (2 * Real.arsinh ‖z r‖) := by
      rw [Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, hNorm,
        show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.cos_two_mul_eq_one_sub, ← hC]
      ring
    rw [hArg, Real.arcosh_cosh]
    exact mul_nonneg two_pos.le (Real.arsinh_nonneg_iff.mpr (norm_nonneg _))
  have hArsinh : LipschitzWith 1 Real.arsinh := by
    apply lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arsinh
    intro x
    change ‖deriv Real.arsinh x‖ ≤ (1 : ℝ)
    rw [(Real.hasDerivAt_arsinh x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg x])
  have hSin : |Real.sin (Real.pi * t) - Real.sin (Real.pi * u)| ≤ Real.pi * |t - u| := by
    have h := Real.abs_sin_sub_sin_le (Real.pi * t) (Real.pi * u)
    simpa only [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] using h
  have hZn : ‖z t - z u‖ = |Real.sin (Real.pi * t) - Real.sin (Real.pi * u)| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖Real.sqrt c - Real.sqrt c‖ ^ 2 +
      ‖Real.sin (Real.pi * t) - Real.sin (Real.pi * u)‖ ^ 2) = _
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hA := hArsinh.dist_le_mul ‖z t‖ ‖z u‖
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hA
  have hZ := (abs_norm_sub_norm_le (z t) (z u)).trans_eq hZn
  rw [hRepr, hRepr, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (Real.pi * |t - u|) :=
      mul_le_mul_of_nonneg_left (hA.trans (hZ.trans hSin)) two_pos.le
    _ = _ := by ring

/-- Conditional on the input transfer spectrum, the finite-width pressure has explicit quadrature error. -/
theorem onsager_pressure_midpoint_error (K : ℝ) (hK : 0 < K)
    (leading : ℕ → ℝ)
    (hSpectrum : ∀ n : ℕ,
      Real.log (leading n) =
        ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
            onsagerDispersion K (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) (n : ℕ) :
    |Real.log (leading n) / ((n : ℝ) + 1) -
      (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))| ≤
      Real.pi / (2 * ((n : ℝ) + 1)) := by
  let f := onsagerDispersion K
  let N : ℝ := (n : ℝ) + 1
  let l (j : ℕ) : ℝ := (j : ℝ) / N
  let m (j : ℕ) : ℝ := ((j : ℝ) + 1 / 2) / N
  let C := Real.pi / N
  have hN : 0 < N := by dsimp [N]; positivity
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro x
    refine Metric.continuousAt_iff.2 ?_
    intro ε hε
    refine ⟨ε / (2 * Real.pi), by positivity, ?_⟩
    intro y hy
    rw [Real.dist_eq] at hy ⊢
    exact (onsager_dispersion_momentum_lipschitz hK y x).trans_lt (by
      have hh := (lt_div_iff₀ (show 0 < 2 * Real.pi by positivity)).1 hy
      simpa only [mul_comm] using hh)
  have hl (j : ℕ) : l j ≤ l (j + 1) := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN.le
  have hWidth (j : ℕ) : l (j + 1) - l j = 1 / N := by
    simp only [l, Nat.cast_add, Nat.cast_one]
    ring
  have hBound (j : ℕ) (x : ℝ) (hx : x ∈ Icc (l j) (l (j + 1))) :
      |f (m j) - f x| ≤ C := by
    have hLeft : m j - l j = (1 / 2) / N := by dsimp [m, l]; ring
    have hRight : l (j + 1) - m j = (1 / 2) / N := by
      simp only [l, m, Nat.cast_add, Nat.cast_one]
      ring
    have hHalf : |m j - x| ≤ (1 / 2) / N := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    calc
      _ ≤ 2 * Real.pi * |m j - x| := onsager_dispersion_momentum_lipschitz hK (m j) x
      _ ≤ 2 * Real.pi * ((1 / 2) / N) := mul_le_mul_of_nonneg_left hHalf (by positivity)
      _ = C := by dsimp [C]; ring
  have hSplit : (∫ t in (0 : ℝ)..1, f t) =
      ∑ j ∈ Finset.range (n + 1), ∫ t in l j..l (j + 1), f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := l) (n := n + 1)
      (fun j _ => hf.intervalIntegrable (l j) (l (j + 1)))
    simpa [l, N, hN.ne'] using h.symm
  have hLower (j : ℕ) :
      (1 / N) * (f (m j) - C) ≤ ∫ t in l j..l (j + 1), f t := by
    rw [← hWidth j, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on (hl j) intervalIntegrable_const (hf.intervalIntegrable _ _)
    intro x hx
    linarith only [(abs_le.mp (hBound j x hx)).2]
  have hUpper (j : ℕ) :
      (∫ t in l j..l (j + 1), f t) ≤ (1 / N) * (f (m j) + C) := by
    rw [← hWidth j, ← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on (hl j) (hf.intervalIntegrable _ _) intervalIntegrable_const
    intro x hx
    linarith only [(abs_le.mp (hBound j x hx)).1]
  have hL := Finset.sum_le_sum (s := Finset.range (n + 1)) (fun j _ => hLower j)
  have hU := Finset.sum_le_sum (s := Finset.range (n + 1)) (fun j _ => hUpper j)
  rw [← hSplit, ← Finset.mul_sum, Finset.sum_sub_distrib] at hL
  rw [← hSplit, ← Finset.mul_sum, Finset.sum_add_distrib] at hU
  have hCount : (∑ _j ∈ Finset.range (n + 1), C) = N * C := by simp [N]
  rw [hCount, mul_sub, ← mul_assoc, one_div_mul_cancel hN.ne', one_mul] at hL
  rw [hCount, mul_add, ← mul_assoc, one_div_mul_cancel hN.ne', one_mul] at hU
  have hError : Real.pi / (2 * N) = C / 2 := by
    dsimp [C]
    field_simp [hN.ne']
  rw [hSpectrum n, hError]
  apply abs_le.mpr
  change -(C / 2) ≤ (N / 2 * Real.log (2 * Real.sinh (2 * K)) +
    (1 / 2) * ∑ j ∈ Finset.range (n + 1), f (m j)) / N -
    (Real.log (2 * Real.sinh (2 * K)) / 2 + (1 / 2) * ∫ t in (0 : ℝ)..1, f t) ∧ _
  have hCancel : (N / 2 * Real.log (2 * Real.sinh (2 * K)) +
    (1 / 2) * ∑ j ∈ Finset.range (n + 1), f (m j)) / N -
    (Real.log (2 * Real.sinh (2 * K)) / 2 + (1 / 2) * ∫ t in (0 : ℝ)..1, f t) =
    ((1 / N) * (∑ j ∈ Finset.range (n + 1), f (m j)) - ∫ t in (0 : ℝ)..1, f t) / 2 := by
    field_simp [hN.ne'] <;> ring
  rw [hCancel]
  exact ⟨by linarith only [hU], by linarith only [hL]⟩

end Coelestis.CriticalPhenomena
