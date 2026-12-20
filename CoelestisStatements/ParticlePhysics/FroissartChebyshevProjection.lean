import CoelestisStatements.AdvancedQuantum.OpticalTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# PP-23 · From Chebyshev coefficients to the scattering partial waves

Define absorptive partial waves by Legendre projection with the convention
that the reconstructed amplitude has weights (2l+1). Orthogonality
removes all Chebyshev modes of degree below (l). The interval projection
is bounded by the uniform error of a polynomial approximant; therefore
geometric Chebyshev coefficients give geometric decay of the actual
Legendre projections, with the same ratio. The Chebyshev expansion and
its geometric majorant are hypotheses. Analyticity and polynomial
boundedness for the physical amplitude, energy-dependent normalization
and the sharp high-energy cross-section claims require further arguments.
-/

set_option autoImplicit false
open Polynomial Polynomial.Chebyshev Set Filter
open Coelestis.AdvancedQuantum

namespace Coelestis.ParticlePhysics

/-- Coefficient for the Legendre expansion with weights (2l+1). -/
noncomputable def froissartLegendreProjection (F : ℝ → ℝ) (l : ℕ) : ℝ :=
  (∫ x in (-1 : ℝ)..1, F x * legendreP l x) / 2

/-- Legendre projection only sees the residual after a lower-degree
approximation, and its norm is bounded by that residual's uniform norm. -/
theorem froissart_projection_of_polynomial_error
    (F : ℝ → ℝ) (hF : Continuous F) (l : ℕ)
    (p : ℝ[X]) (hp : p.natDegree < l) (ε : ℝ) (hε : 0 ≤ ε)
    (hError : ∀ x ∈ Icc (-1 : ℝ) 1, |F x - p.eval x| ≤ ε) :
    |froissartLegendreProjection F l| ≤ ε := by
  have hInterval : (-1 : ℝ) ≤ 1 := by norm_num
  have hP := continuous_legendreP l
  have hεP : Continuous (fun x => ε * |legendreP l x|) := continuous_const.mul hP.abs
  have hAvg (x : ℝ) : |legendreP l x| ≤ (1 + legendreP l x * legendreP l x) / 2 := by
    nlinarith [sq_nonneg (|legendreP l x| - 1), sq_abs (legendreP l x)]
  have hDom : Continuous (fun x => (1 + legendreP l x * legendreP l x) / 2) :=
    (continuous_const.add (hP.mul hP)).div_const _
  have hL1 : (∫ x in (-1 : ℝ)..1, |legendreP l x|) ≤ 2 := by
    refine (intervalIntegral.integral_mono_on hInterval (hP.abs.intervalIntegrable _ _)
      (hDom.intervalIntegrable _ _) (fun x _ => hAvg x)).trans ?_
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (f := fun _ => 1) (g := fun x => legendreP l x * legendreP l x)
        (continuous_const.intervalIntegrable _ _) ((hP.mul hP).intervalIntegrable _ _),
      integral_legendreP_sq l]
    have hConst : (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by norm_num
    rw [hConst]
    have hDen : (0 : ℝ) < 2 * (l : ℝ) + 1 := by positivity
    have hRatio : 2 / (2 * (l : ℝ) + 1) ≤ 2 := by
      apply (div_le_iff₀ hDen).2
      linarith [Nat.cast_nonneg (α := ℝ) l]
    linarith
  have hOrth : (∫ x in (-1 : ℝ)..1, p.eval x * legendreP l x) = 0 := by
    simp_rw [← legendrePoly_eval]
    rw [integral_mul_legendrePoly, iterate_derivative_eq_zero hp]
    simp
  have hSplit : (∫ x in (-1 : ℝ)..1, (F x - p.eval x) * legendreP l x) =
      ∫ x in (-1 : ℝ)..1, F x * legendreP l x := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub
      (f := fun x => F x * legendreP l x) (g := fun x => p.eval x * legendreP l x)
      ((hF.mul hP).intervalIntegrable _ _) ((p.continuous.mul hP).intervalIntegrable _ _),
      hOrth, sub_zero]
  have hNorm : ‖∫ x in (-1 : ℝ)..1, (F x - p.eval x) * legendreP l x‖ ≤
      ∫ x in (-1 : ℝ)..1, ε * |legendreP l x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le hInterval _ (hεP.intervalIntegrable _ _)
    filter_upwards with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hError x ⟨hx.1.le, hx.2⟩) (abs_nonneg _)
  rw [Real.norm_eq_abs, hSplit, intervalIntegral.integral_const_mul] at hNorm
  unfold froissartLegendreProjection
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    (hNorm.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hL1 hε))

/-- Geometric Chebyshev decay controls every positive-index Legendre
projection, without identifying the two sequences of coefficients. -/
theorem froissart_projection_of_chebyshev_series
    (F : ℝ → ℝ) (hF : Continuous F) (c : ℕ → ℝ)
    (M q : ℝ) (hM : 0 ≤ M) (hq : 0 ≤ q) (hqOne : q < 1)
    (hCoeff : ∀ n, |c n| ≤ M * q ^ n)
    (hSeries : ∀ x ∈ Icc (-1 : ℝ) 1, F x =
      ∑' n : ℕ, c n * (T ℝ (n : ℤ)).eval x)
    (l : ℕ) (hl : 0 < l) :
    |froissartLegendreProjection F l| ≤ M * q ^ l / (1 - q) := by
  let p : ℝ[X] := ∑ n ∈ Finset.range l, C (c n) * T ℝ (n : ℤ)
  have hp : p.natDegree < l := by
    have h : p.natDegree ≤ l - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro n hn
      refine (natDegree_C_mul_le _ _).trans ?_
      simpa [natDegree_T] using (show n ≤ l - 1 from Nat.le_sub_one_of_lt (Finset.mem_range.mp hn))
    omega
  refine froissart_projection_of_polynomial_error F hF l p hp _
    (div_nonneg (mul_nonneg hM (pow_nonneg hq l)) (sub_nonneg.mpr hqOne.le)) ?_
  intro x hx
  let f : ℕ → ℝ := fun n => c n * (T ℝ (n : ℤ)).eval x
  have hf (n : ℕ) : ‖f n‖ ≤ M * q ^ n := by
    change ‖c n * (T ℝ (n : ℤ)).eval x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    have hT := abs_eval_T_real_le_one (n : ℤ) (abs_le.mpr hx)
    calc
      _ ≤ |c n| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
      _ ≤ _ := by simpa using hCoeff n
  have hg := (hasSum_geometric_of_lt_one hq hqOne).mul_left M
  have hSum : Summable f := Summable.of_norm_bounded hg.summable hf
  have hEval : p.eval x = ∑ n ∈ Finset.range l, f n := by
    change Polynomial.evalRingHom x (∑ n ∈ Finset.range l, C (c n) * T ℝ (n : ℤ)) = _
    rw [map_sum]
    simp [f]
  have hTail : F x - p.eval x = ∑' j : ℕ, f (j + l) := by
    rw [hSeries x hx, hEval, ← hSum.sum_add_tsum_nat_add l]
    abel
  rw [← Real.norm_eq_abs, hTail, div_eq_mul_inv]
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one hq hqOne).mul_left (M * q ^ l))
    (fun n => (hf (n + l)).trans_eq ?_)
  rw [pow_add]
  ring

end Coelestis.ParticlePhysics
