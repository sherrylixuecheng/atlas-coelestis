import Coelestis.Response.RosenfeldKuboWeakBoundary

/-! # RS-14 · A gap-two detector with both boundary terms

With transition product 1+i and detector 9−ω² on [−3,3], the two real
principal values are ±(12+5 log 5). The full detector signal is
24+10 log 5−10π, which retains both the dispersive and signed atomic terms.
-/

set_option autoImplicit false

open Matrix Filter MeasureTheory Set Coelestis.Response Coelestis.AMOPhysics
open scoped Topology ComplexConjugate

namespace CoelestisTest.Response

private def e (i : Fin 2) : ℝ := if i = 0 then 0 else 2
private def electric : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def magnetic : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1 - Complex.I; 1 + Complex.I, 0]
private def μ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![electric, 0, 0]
private def m : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![magnetic, 0, 0]
private noncomputable def detector (ω : ℝ) : ℝ := 9 - ω ^ 2

private theorem electricHermitian (a : Fin 3) : (μ a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [μ, electric, Matrix.conjTranspose_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

private theorem magneticHermitian (a : Fin 3) : (m a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [m, magnetic, Matrix.conjTranspose_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_eq_add_neg]

private theorem transition : (∑ a, μ a 0 1 * m a 1 0) = 1 + Complex.I := by
  simp [μ, m, electric, magnetic, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]

private theorem detector_continuous : Continuous detector := by
  unfold detector
  fun_prop

private theorem detector_secant (c ω : ℝ) (hc : c ∈ Icc (-2 : ℝ) 2)
    (hω : ω ∈ Icc (-3 : ℝ) 3) :
    |detector ω - detector c| ≤ 5 * |c - ω| := by
  have hFactor : detector ω - detector c = (c + ω) * (c - ω) := by
    unfold detector
    ring
  have hAdd : |c + ω| ≤ 5 := abs_le.mpr
    ⟨by linarith [hc.1, hω.1], by linarith [hc.2, hω.2]⟩
  rw [hFactor, abs_mul]
  exact mul_le_mul_of_nonneg_right hAdd (abs_nonneg _)

private theorem detector_integral (c : ℝ) :
    (∫ ω in (-3 : ℝ)..3, (detector ω - detector c) / (c - ω)) = 6 * c := by
  have hEq : (∫ ω in (-3 : ℝ)..3, (detector ω - detector c) / (c - ω)) =
      ∫ ω in (-3 : ℝ)..3, c + ω := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne c] with ω hω _
    apply (div_eq_iff (sub_ne_zero.mpr hω.symm)).2
    unfold detector
    ring
  have hConst : IntervalIntegrable (fun _ : ℝ => c) volume (-3 : ℝ) 3 :=
    continuous_const.intervalIntegrable _ _
  have hId : IntervalIntegrable (fun ω : ℝ => ω) volume (-3 : ℝ) 3 :=
    continuous_id.intervalIntegrable _ _
  rw [hEq, intervalIntegral.integral_add hConst hId, intervalIntegral.integral_const, integral_id]
  norm_num [smul_eq_mul]

private theorem positiveShift :
    fanoBandShift (-3) 3 2 detector = 12 + 5 * Real.log 5 := by
  rw [fanoBandShift, detector_integral, fanoFlatShift]
  norm_num [detector]
  ring

private theorem negativeShift :
    fanoBandShift (-3) 3 (-2) detector = -(12 + 5 * Real.log 5) := by
  rw [fanoBandShift, detector_integral, fanoFlatShift]
  norm_num [detector]

example :
    Tendsto (fun ε : ℝ =>
      (∫ ω in (-3 : ℝ)..2 - ε, detector ω / (2 - ω)) +
        ∫ ω in 2 + ε..3, detector ω / (2 - ω)) (𝓝[>] (0 : ℝ))
      (𝓝 (12 + 5 * Real.log 5)) := by
  rw [← positiveShift]
  apply rosenfeld_bandShift_pole_deleted (-3) 3 2 5 detector
    (by norm_num) (by norm_num) detector_continuous (by norm_num)
  exact fun ω hω => detector_secant 2 ω (by norm_num) hω

private theorem gapTwo : e 1 - e 0 = 2 := by norm_num [e]

private theorem lastIndex (n : Fin 2) (hn : n ≠ 0) : n = 1 := by
  fin_cases n
  · exact (hn rfl).elim
  · rfl

private theorem fixturePoles (n : Fin 2) (hn : n ≠ 0) :
    e n - e 0 ∈ Ioo (-3 : ℝ) 3 ∧ -(e n - e 0) ∈ Ioo (-3 : ℝ) 3 := by
  rw [lastIndex n hn, gapTwo]
  norm_num [mem_Ioo]

private theorem fixtureSecant (n : Fin 2) (hn : n ≠ 0) (ω : ℝ) (hω : ω ∈ Icc (-3 : ℝ) 3) :
    |detector ω - detector (e n - e 0)| ≤ 5 * |e n - e 0 - ω| ∧
      |detector ω - detector (-(e n - e 0))| ≤ 5 * |-(e n - e 0) - ω| := by
  rw [lastIndex n hn, gapTwo]
  have hc : (2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num [mem_Icc]
  have hc' : (-2 : ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num [mem_Icc]
  exact ⟨detector_secant 2 ω hc hω, detector_secant (-2) ω hc' hω⟩

private theorem fixtureLimitValue :
    (1 + Complex.I) *
        ((fanoBandShift (-3) 3 2 detector : ℂ) + (Real.pi * detector 2 : ℝ) * Complex.I) -
      conj (1 + Complex.I) *
        ((fanoBandShift (-3) 3 (-2) detector : ℂ) + (Real.pi * detector (-2) : ℝ) * Complex.I) =
      ((24 + 10 * Real.log 5 - 10 * Real.pi : ℝ) : ℂ) := by
  rw [positiveShift, negativeShift, map_add, map_one, Complex.conj_I]
  apply Complex.ext
  · norm_num [detector, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im] <;> ring
  · norm_num [detector, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im] <;> ring

example :
    Tendsto (fun η => ∫ ω in (-3 : ℝ)..3, (detector ω : ℂ) * rosenfeldDampedTrace e μ m 0 η ω)
      (𝓝[>] (0 : ℝ)) (𝓝 ((24 + 10 * Real.log 5 - 10 * Real.pi : ℝ) : ℂ)) := by
  have h := (rosenfeld_switched_trace_band_boundary e μ m 0 electricHermitian magneticHermitian
    (-3) 3 5 detector detector_continuous (by norm_num) fixturePoles fixtureSecant).2
  have hErase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [hErase, Finset.sum_singleton] at h
  dsimp only at h
  rw [gapTwo, transition, fixtureLimitValue] at h
  exact h

end CoelestisTest.Response
