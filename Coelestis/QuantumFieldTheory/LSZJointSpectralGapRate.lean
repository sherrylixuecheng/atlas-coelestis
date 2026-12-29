import Coelestis.QuantumFieldTheory.LSZJointMeasureAtom

/-!
# QF-07 · Finite-width error for isolated joint LSZ spectral data

In a supplied joint spectral representation, each signed external offset
is regularized by an imaginary width εᵢ > 0. The full shell atom has
multiplier exactly one. If almost every other spectral point is separated
from the shell by at least δ > 0 in at least one coordinate, then that
factor suppresses the product by at least one power of the maximal width.
The other factors are bounded by one. Integrating gives an error of at
most (εmax/δ) times the L¹ norm of the supplied vertex.

This is a quantitative bound for existing spectral data. The derivation
of that data from the interacting time-ordered correlator and its
identification with scattering matrix elements remain separate.
Catalogue id: QF-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory Set
open scoped BigOperators

/-- The norm of an external-shell multiplier is bounded by width over the off-shell gap. -/
theorem lsz_shell_kernel_norm_le_of_gap {m s ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hGap : δ ≤ |s - m|) :
    ‖lszShellKernel m ε s‖ ≤ ε / δ := by
  have hDen : δ ≤ ‖(m : ℂ) + (ε : ℂ) * Complex.I - s‖ := by
    have hRe := Complex.abs_re_le_norm ((m : ℂ) + (ε : ℂ) * Complex.I - s)
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hRe
    exact hGap.trans (by rwa [abs_sub_comm s m])
  simpa only [lszShellKernel, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using
    div_le_div_of_nonneg_left hε.le hδ hDen

/-- An isolated full shell has a joint finite-width amputation error bound. -/
theorem lsz_joint_measure_shell_gap_rate {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m ε : ι → ℝ) (V : (ι → ℝ) → ℂ)
    (hV : Measurable V) (hInt : Integrable V μ) {δ εmax : ℝ}
    (hδ : 0 < δ) (hMax : 0 ≤ εmax) (hε : ∀ i, 0 < ε i) (hεmax : ∀ i, ε i ≤ εmax)
    (hSep : ∀ᵐ s ∂μ, s = m ∨ ∃ i, δ ≤ |s i - m i|) :
    ‖(∫ s, V s * ∏ i, lszShellKernel (m i) (ε i) (s i) ∂μ) - μ.real {m} • V m‖ ≤
      (εmax / δ) * ∫ s, ‖V s‖ ∂μ := by
  classical
  let K : (ι → ℝ) → ℂ := fun s => ∏ i, lszShellKernel (m i) (ε i) (s i)
  let J : (ι → ℝ) → ℂ := ({m} : Set (ι → ℝ)).indicator V
  have hAtShell (i : ι) : lszShellKernel (m i) (ε i) (m i) = 1 := by
    have hne : ((ε i : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (hε i).ne') Complex.I_ne_zero
    simp [lszShellKernel, add_sub_cancel_left, hne]
  have hProductBound (s : ι → ℝ) : ‖K s‖ ≤ 1 := by
    refine (Finset.norm_prod_le Finset.univ _).trans ?_
    exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
      (fun i _ => lsz_shell_kernel_norm_le (m i) (ε i) (s i))).trans_eq (by simp)
  have hMeas : Measurable (fun s => V s * K s) := by
    apply hV.mul
    unfold K
    apply Finset.measurable_prod
    intro i _
    unfold lszShellKernel
    fun_prop
  have hVK : Integrable (fun s => V s * K s) μ := by
    apply hInt.norm.mono' hMeas.aestronglyMeasurable
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hProductBound s)
  have hJ : Integrable J μ := hInt.indicator (measurableSet_singleton m)
  have hDefect : ∀ᵐ s ∂μ, ‖V s * K s - J s‖ ≤ (εmax / δ) * ‖V s‖ := by
    filter_upwards [hSep] with s hs
    rcases hs with rfl | ⟨i, hi⟩
    · simp [K, J, hAtShell, mul_nonneg (div_nonneg hMax hδ.le) (norm_nonneg (V s))]
    · have hNe : s ≠ m := by
        intro hEq
        subst s
        have h : δ ≤ 0 := by simpa using hi
        exact (not_le_of_gt hδ) h
      have hOneFactor : ‖lszShellKernel (m i) (ε i) (s i)‖ ≤ εmax / δ :=
        (lsz_shell_kernel_norm_le_of_gap (hε i) hδ hi).trans
          (div_le_div_of_nonneg_right (hεmax i) hδ.le)
      have hRest : ‖∏ j ∈ Finset.univ.erase i, lszShellKernel (m j) (ε j) (s j)‖ ≤ 1 := by
        refine (Finset.norm_prod_le _ _).trans ?_
        exact (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
          (fun j _ => lsz_shell_kernel_norm_le (m j) (ε j) (s j))).trans_eq (by simp)
      have hK : ‖K s‖ ≤ εmax / δ := by
        unfold K
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hRest).trans hOneFactor
      rw [show J s = 0 by simp [J, hNe], sub_zero, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hAtom : (∫ s, J s ∂μ) = μ.real {m} • V m := by
    unfold J
    rw [integral_indicator (measurableSet_singleton m), integral_singleton]
  change ‖(∫ s, V s * K s ∂μ) - μ.real {m} • V m‖ ≤ _
  rw [← hAtom, ← integral_sub hVK hJ, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hInt.norm.const_mul _) hDefect

end Coelestis.QuantumFieldTheory
