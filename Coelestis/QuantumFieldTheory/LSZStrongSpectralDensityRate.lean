import Coelestis.QuantumFieldTheory.LSZStrongSpectralReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# QF-07 · Strong spectral amputation with a bounded continuum density

The exact squared norm of the one-leg Hilbert-space error is the integral of
the squared modulus of the shell kernel against the vector spectral measure
restricted off the shell atom. On the real axis that squared modulus is
Lorentzian and its Lebesgue integral is pi times the regulator width. Thus
domination of the off-shell measure by M times Lebesgue measure gives
a squared error at most pi M times the width, without a spectral gap.

This is a spectral estimate for a given projection-valued measure. The
construction of that measure from an interacting time-ordered correlator
and its in/out interpretation remain separate. For the reduction formula
context see Lehmann, Symanzik and Zimmermann (1955), DOI 10.1007/BF02731765.
-/

set_option autoImplicit false
open MeasureTheory Set Hilbert6.Spectral
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Coelestis.QuantumFieldTheory

/-- The squared modulus of the spectral-shell kernel is a positive Lorentzian. -/
theorem lsz_shell_norm_sq_lorentzian (m ε s : ℝ) (hε : 0 < ε) :
    ‖lszShellKernel m ε s‖ ^ 2 = (1 + (ε⁻¹ * (s - m)) ^ 2)⁻¹ := by
  rw [lszShellKernel, norm_div, norm_mul, Complex.norm_I, mul_one, div_pow,
    ← Complex.normSq_eq_norm_sq ((m : ℂ) + (ε : ℂ) * Complex.I - s)]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have hDen : (m - s) * (m - s) + ε * ε ≠ 0 := by
    nlinarith [sq_pos_of_pos hε, sq_nonneg (m - s)]
  have hPos : 1 + (ε⁻¹ * (s - m)) ^ 2 ≠ 0 := by positivity
  field_simp [hDen, hPos, hε.ne'] <;> ring

/-- The Lebesgue integral of the squared shell kernel is exactly pi times its width. -/
theorem lsz_shell_norm_sq_integral (m ε : ℝ) (hε : 0 < ε) :
    Integrable (fun s => ‖lszShellKernel m ε s‖ ^ 2) ∧
      (∫ s, ‖lszShellKernel m ε s‖ ^ 2) = Real.pi * ε := by
  let K := fun s : ℝ => (1 + (ε⁻¹ * s) ^ 2)⁻¹
  have hK : Integrable K := integrable_inv_one_add_mul_sq (inv_ne_zero hε.ne')
  have hShift (s : ℝ) : ‖lszShellKernel m ε s‖ ^ 2 = K (s + -m) := by
    simpa only [K, sub_eq_add_neg] using lsz_shell_norm_sq_lorentzian m ε s hε
  simp_rw [hShift]
  constructor
  · exact hK.comp_add_right (-m)
  · rw [integral_add_right_eq_self K (-m)]
    change (∫ s : ℝ, (1 + (ε⁻¹ * s) ^ 2)⁻¹) = Real.pi * ε
    rw [integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hε), div_inv_eq_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact squared error excludes the shell atom, which is reproduced
without error at every positive width. -/
theorem lsz_pvm_shell_error_sq (P : ProjectionValuedMeasure ℝ H) (v : H)
    (m ε : ℝ) (hε : 0 < ε) :
    ‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2 =
      ∫ s in ({m} : Set ℝ)ᶜ, ‖lszShellKernel m ε s‖ ^ 2 ∂(P.assoc v) := by
  classical
  let f : ℝ → ℂ := ({m} : Set ℝ).indicator (1 : ℝ → ℂ)
  let d : ℝ → ℂ := fun s => lszShellKernel m ε s - f s
  have hKernel : lszShellKernel m ε ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    exact ⟨by unfold lszShellKernel; fun_prop, 1, lsz_shell_kernel_norm_le m ε⟩
  have hf : f ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    refine ⟨measurable_const.indicator (measurableSet_singleton m), 1, fun s => ?_⟩
    by_cases hs : s = m <;> simp [f, hs]
  have hd : d ∈ BddMeasurable ℝ := (BddMeasurable ℝ).sub_mem hKernel hf
  have hStar : (fun s => (starRingEnd ℂ) (d s)) ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    obtain ⟨hm, C, hC⟩ := mem_bddMeasurable.mp hd
    exact ⟨Complex.continuous_conj.measurable.comp hm, C, fun s => by simpa using hC s⟩
  let G : ℝ → ℂ := fun s => (starRingEnd ℂ) (d s) * d s
  have hG : G ∈ BddMeasurable ℝ := by
    obtain ⟨hdMeas, C, hC⟩ := mem_bddMeasurable.mp hd
    rw [mem_bddMeasurable]
    refine ⟨(mem_bddMeasurable.mp hStar).1.mul hdMeas, C * C, fun s => ?_⟩
    change ‖conj (d s) * d s‖ ≤ C * C
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC s) (hC s) (norm_nonneg _) ((norm_nonneg (d s)).trans (hC s))
  have hDiff : P.integral d = P.integral (lszShellKernel m ε) - P {m} := by
    have hAdd := P.integral_add hd hf
    have hDecomp : d + f = lszShellKernel m ε := by
      funext s
      exact sub_add_cancel _ _
    rw [hDecomp, show P.integral f = P {m} from P.integral_indicator (measurableSet_singleton m)]
      at hAdd
    exact eq_sub_of_add_eq hAdd.symm
  have hNorm : ((‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2 : ℝ) : ℂ) =
      ∫ s, G s ∂(P.assoc v) := by
    rw [← P.inner_integral hG v]
    change _ = ⟪v, P.integral ((fun s => (starRingEnd ℂ) (d s)) * d) v⟫_ℂ
    rw [P.integral_mul hStar hd, P.integral_conj hd]
    change _ = ⟪v, (ContinuousLinearMap.adjoint (P.integral d)) (P.integral d v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, hDiff,
      sub_apply, Complex.ofReal_pow] <;> rfl
  have hPoint (s : ℝ) :
      G s = ((({m} : Set ℝ)ᶜ.indicator (fun x => ‖lszShellKernel m ε x‖ ^ 2) s : ℝ) : ℂ) := by
    have hOne : lszShellKernel m ε m = 1 := by
      have he : (ε : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') Complex.I_ne_zero
      simp [lszShellKernel, add_sub_cancel_left, he]
    by_cases hs : s = m
    · subst s
      simp [G, d, f, hOne]
    · simp only [G, d, f, hs, mem_singleton_iff, indicator_of_notMem, sub_zero,
        mem_compl_iff, not_false_eq_true, indicator_of_mem]
      change conj (lszShellKernel m ε s) * lszShellKernel m ε s = _
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [show G = fun s => ((({m} : Set ℝ)ᶜ.indicator (fun x => ‖lszShellKernel m ε x‖ ^ 2)
    s : ℝ) : ℂ) from funext hPoint, integral_complex_ofReal,
    integral_indicator (measurableSet_singleton m).compl] at hNorm
  exact Complex.ofReal_injective hNorm

/-- A bounded off-atom vector spectral density gives an explicit strong
spectral-amputation error bound without a spectral gap. -/
theorem lsz_pvm_shell_density_error (P : ProjectionValuedMeasure ℝ H) (v : H)
    (m ε : ℝ) (hε : 0 < ε) (M : ℝ≥0)
    (hDensity : (P.assoc v).restrict ({m} : Set ℝ)ᶜ ≤ (M : ℝ≥0∞) • volume) :
    ‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2 ≤ (M : ℝ) * (Real.pi * ε) := by
  obtain ⟨hInt, hMass⟩ := lsz_shell_norm_sq_integral m ε hε
  rw [lsz_pvm_shell_error_sq P v m ε hε]
  have h := integral_mono_measure hDensity
    (Filter.Eventually.of_forall fun s => sq_nonneg ‖lszShellKernel m ε s‖)
    (hInt.smul_measure (ENNReal.coe_ne_top (r := M)))
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, hMass] at h
  exact h

end Coelestis.QuantumFieldTheory
