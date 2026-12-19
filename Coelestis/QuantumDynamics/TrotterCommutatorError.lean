import FQChem.Dynamics.DigitalAlgorithms.LieTrotter
import Mathlib.Analysis.Calculus.MeanValue

/-!
# QD-29 · Lie–Trotter commutator defect and first-order error

For two bounded generators in a real Banach algebra, the defect between
the split and exact one-step exponentials has first derivative zero and
second derivative [A,B] at time zero. The derivative estimate yields a local
quadratic norm bound with constant ‖[A,B]‖+ε for any ε>0. Combining this with
the imported telescoping bound gives first-order total error at contractive
steps. The estimate is for sufficiently small substeps. No unbounded generator
or Strang formula is used.
-/

namespace Coelestis.QuantumDynamics

open NormedSpace Filter Topology Set

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Difference between the split and exact one-step exponentials. -/
noncomputable def trotterDefect (A B : R) (h : ℝ) : R :=
  exp (h • A) * exp (h • B) - exp (h • (A + B))

private theorem trotter_defect_hasDerivAt (A B : R) (h : ℝ) :
    HasDerivAt (trotterDefect A B)
      (exp (h • A) * A * exp (h • B) + exp (h • A) * (exp (h • B) * B) -
        exp (h • (A + B)) * (A + B)) h :=
  ((hasDerivAt_exp_smul_const A h).fun_mul (hasDerivAt_exp_smul_const B h)).fun_sub
    (hasDerivAt_exp_smul_const (A + B) h)

/-- The second derivative of the one-step defect at zero is the commutator. -/
theorem trotter_defect_second_derivative (A B : R) :
    HasDerivAt (deriv (trotterDefect A B)) (A * B - B * A) 0 := by
  have hEq : deriv (trotterDefect A B) = fun h =>
      exp (h • A) * A * exp (h • B) + exp (h • A) * (exp (h • B) * B) -
        exp (h • (A + B)) * (A + B) :=
    funext fun h => (trotter_defect_hasDerivAt A B h).deriv
  have hd (Z : R) : HasDerivAt (fun h : ℝ => exp (h • Z)) Z 0 := by
    simpa using hasDerivAt_exp_smul_const Z (0 : ℝ)
  have h₁ := ((hd A).fun_mul (hasDerivAt_const (0 : ℝ) A)).fun_mul (hd B)
  have h₂ := (hd A).fun_mul ((hd B).fun_mul (hasDerivAt_const (0 : ℝ) B))
  have h₃ := (hd (A + B)).fun_mul (hasDerivAt_const (0 : ℝ) (A + B))
  rw [hEq]
  convert ((h₁.fun_add h₂).fun_sub h₃) using 1
  simp
  noncomm_ring

/-- For contractive split and exact steps, the error at time t is bounded by
(‖[A,B]‖+ε)t²/n once the positive substep t/n is sufficiently small. -/
theorem trotter_contractive_error (A B : R) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, ∀ (t : ℝ) (n : ℕ), 0 ≤ t → 0 < n → t / n < δ →
      ‖exp ((t / n) • A) * exp ((t / n) • B)‖ ≤ 1 →
      ‖exp ((t / n) • (A + B))‖ ≤ 1 →
      ‖(exp ((t / n) • A) * exp ((t / n) • B)) ^ n - exp (t • (A + B))‖
        ≤ (‖A * B - B * A‖ + ζ) * t ^ 2 / n := by
  have hzero : trotterDefect A B 0 = 0 := by simp [trotterDefect]
  have hd0 : deriv (trotterDefect A B) 0 = 0 := by
    simpa using (trotter_defect_hasDerivAt A B 0).deriv
  have hNear : ∀ᶠ h in 𝓝 (0 : ℝ), ‖deriv (trotterDefect A B) h‖ ≤
      (‖A * B - B * A‖ + ζ) * |h| := by
    have hRem := (trotter_defect_second_derivative A B).isLittleO.bound hζ
    filter_upwards [hRem] with h hh
    simp only [hd0, sub_zero, Real.norm_eq_abs] at hh
    have he := norm_add_le (deriv (trotterDefect A B) h - h • (A * B - B * A))
      (h • (A * B - B * A))
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at he
    linarith
  obtain ⟨δ, hδ, hBound⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨δ, hδ, fun t n ht hn hsmall hs he => ?_⟩
  let h := t / (n : ℝ)
  let C := ‖A * B - B * A‖ + ζ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 ≤ h := div_nonneg ht hn'.le
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) hζ.le
  have hLocal : ‖trotterDefect A B h‖ ≤ C * h * h := by
    have hMVT := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := h)
      (f := trotterDefect A B) (f' := deriv (trotterDefect A B)) (C := C * h)
      (fun x _ => ((trotter_defect_hasDerivAt A B x).differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun x hx => by
        have hdist : dist x 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
          exact hx.2.trans hsmall
        exact (hBound hdist).trans (by
          rw [abs_of_nonneg hx.1]
          exact mul_le_mul_of_nonneg_left hx.2.le hC)) h ⟨hh, le_rfl⟩
    simpa [hzero] using hMVT
  let +nondep : NormedAlgebra ℚ R := .restrictScalars ℚ ℝ R
  have hExact : exp (h • (A + B)) ^ n = exp (t • (A + B)) := by
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    dsimp [h]
    field_simp
  calc
    _ ≤ (n : ℝ) * ‖trotterDefect A B h‖ := by
      rw [← hExact]
      exact FQChem.Dynamics.globalStepError _ _ hs he n
    _ ≤ (n : ℝ) * (C * h * h) := mul_le_mul_of_nonneg_left hLocal hn'.le
    _ = _ := by
      dsimp [h, C]
      field_simp
      <;> ring

end Coelestis.QuantumDynamics
