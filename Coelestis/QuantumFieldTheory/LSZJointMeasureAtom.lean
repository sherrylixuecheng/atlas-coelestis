import Mathlib

/-!
# QF-07 · Joint shell extraction for correlated spectral measures

Independent imaginary offsets may tend to zero at different rates.
Multiplying each spectral denominator by its shell offset gives a
bounded ratio converging pointwise to the corresponding shell indicator.
For a general joint measure, dominated convergence extracts the
simultaneous spectral atom weighted by the vertex at the joint shell.
No product decomposition of the measure is needed. The joint spectral
representation of interacting time-ordered functions and identification
of their residues with in/out scattering amplitudes remain separate.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Imaginary external-shell offset divided by the shifted spectral denominator. -/
noncomputable def lszShellKernel (m ε s : ℝ) : ℂ :=
  ((ε : ℂ) * Complex.I) / ((m : ℂ) + (ε : ℂ) * Complex.I - s)

/-- The regularized shell kernel has modulus at most one. -/
lemma lsz_shell_kernel_norm_le (m ε s : ℝ) : ‖lszShellKernel m ε s‖ ≤ 1 := by
  have hDen : |ε| ≤ ‖(m : ℂ) + (ε : ℂ) * Complex.I - s‖ := by
    simpa [Complex.mul_im] using Complex.abs_im_le_norm ((m : ℂ) + (ε : ℂ) * Complex.I - s)
  simp only [lszShellKernel, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases hz : (m : ℂ) + (ε : ℂ) * Complex.I - s = 0
  · simp [hz]
  · exact (div_le_one (norm_pos_iff.mpr hz)).mpr hDen

/-- Through positive widths, the kernel converges to the shell indicator. -/
lemma lsz_shell_kernel_tendsto (m s : ℝ) :
    Tendsto (fun ε => lszShellKernel m ε s) (𝓝[>] (0 : ℝ))
      (𝓝 (({m} : Set ℝ).indicator (fun _ => (1 : ℂ)) s)) := by
  by_cases hs : s = m
  · subst m
    have hEq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (1 : ℂ) = lszShellKernel s ε s := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
      have he : (ε : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hε).ne') Complex.I_ne_zero
      simp [lszShellKernel, add_sub_cancel_left, he]
    simpa using tendsto_const_nhds.congr' hEq
  · have ht : Tendsto (fun ε : ℝ => (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => (ε : ℂ) * Complex.I) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hDen : Tendsto (fun ε : ℝ => (m : ℂ) + (ε : ℂ) * Complex.I - s)
        (𝓝[>] (0 : ℝ)) (𝓝 ((m : ℂ) - s)) := by
      simpa using (ht.const_add (m : ℂ)).sub_const (s : ℂ)
    have hne : (m : ℂ) - s ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hs))
    simpa [lszShellKernel, hs, Pi.div_def] using ht.div hDen hne

/-- Simultaneous external-leg residues of a joint spectral integral retain
only the common atom, even for correlated measures. -/
theorem lsz_joint_measure_shell_atom {ι X : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m : ι → ℝ)
    (F : Filter X) [F.IsCountablyGenerated]
    (ε : ι → X → ℝ) (V : (ι → ℝ) → ℂ) (hV : Measurable V) (hInt : Integrable V μ)
    (hε : ∀ i, Tendsto (ε i) F (𝓝[>] (0 : ℝ))) :
    Tendsto (fun x => ∫ s, V s * ∏ i, lszShellKernel (m i) (ε i x) (s i) ∂μ) F
      (𝓝 (μ.real {m} • V m)) := by
  classical
  let K (x : X) (s : ι → ℝ) : ℂ := ∏ i, lszShellKernel (m i) (ε i x) (s i)
  let f : (ι → ℝ) → ℂ := ({m} : Set (ι → ℝ)).indicator V
  have hPoint (s : ι → ℝ) : Tendsto (fun x => V s * K x s) F (𝓝 (f s)) := by
    have ht : Tendsto (fun x => K x s) F
        (𝓝 (∏ i, (({m i} : Set ℝ).indicator (fun _ => (1 : ℂ)) (s i)))) :=
      tendsto_finsetProd Finset.univ (fun i _ => (lsz_shell_kernel_tendsto (m i) (s i)).comp (hε i))
    have he : V s * (∏ i, (({m i} : Set ℝ).indicator (fun _ => (1 : ℂ)) (s i))) = f s := by
      by_cases hs : s = m
      · subst s
        simp [f]
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (show
          ({m i} : Set ℝ).indicator (fun _ => (1 : ℂ)) (s i) = 0 by simp [hi])]
        simp [f, hs]
    exact he ▸ (ht.const_mul (V s))
  have hBound (x : X) (s : ι → ℝ) : ‖V s * K x s‖ ≤ ‖V s‖ := by
    have hProd : ‖K x s‖ ≤ 1 := by
      refine (Finset.norm_prod_le _ _).trans ?_
      exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        (fun i _ => lsz_shell_kernel_norm_le (m i) (ε i x) (s i))).trans_eq (by simp)
    calc
      ‖V s * K x s‖ = ‖V s‖ * ‖K x s‖ := norm_mul _ _
      _ ≤ ‖V s‖ * 1 := mul_le_mul_of_nonneg_left hProd (norm_nonneg _)
      _ = ‖V s‖ := mul_one _
  have hMeas (x : X) : AEStronglyMeasurable (fun s => V s * K x s) μ := by
    apply Measurable.aestronglyMeasurable
    apply hV.mul
    unfold K
    apply Finset.measurable_prod
    intro i _
    unfold lszShellKernel
    fun_prop
  have hLimit : Tendsto (fun x => ∫ s, V s * K x s ∂μ) F (𝓝 (∫ s, f s ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun s => ‖V s‖)
      (Eventually.of_forall hMeas)
      (Eventually.of_forall fun x => Eventually.of_forall (hBound x)) hInt.norm
      (Eventually.of_forall hPoint)
  have hAtom : (∫ s, f s ∂μ) = μ.real {m} • V m := by
    unfold f
    rw [integral_indicator (measurableSet_singleton m), integral_singleton]
  exact hAtom ▸ hLimit

end Coelestis.QuantumFieldTheory
