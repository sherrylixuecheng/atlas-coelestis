import Coelestis.QuantumFieldTheory.LSZJointMeasureAtom
import Hilbert6.Spectral.OperatorIntegral

/-!
# QF-07 · Strong spectral amputation with a bounded vertex

The bounded mass-shell multiplier converges strongly to the actual
singleton projection of a projection-valued measure, even without a
spectral gap. Apply this on both sides of a bounded transition operator
to identify the two-leg amputated matrix element as its compression to
the selected sectors. An interacting time-ordered correlator would need
an independent derivation of this external spectral representation.
-/

set_option autoImplicit false
open Filter MeasureTheory Set Hilbert6.Spectral
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

private theorem lsz_shell_kernel_norm_le (m ε s : ℝ) : ‖lszShellKernel m ε s‖ ≤ 1 := by
  have hDen : |ε| ≤ ‖(m : ℂ) + (ε : ℂ) * Complex.I - s‖ := by
    simpa [Complex.mul_im] using Complex.abs_im_le_norm ((m : ℂ) + (ε : ℂ) * Complex.I - s)
  simp only [lszShellKernel, norm_div, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases hz : (m : ℂ) + (ε : ℂ) * Complex.I - s = 0
  · simp [hz]
  · exact (div_le_one (norm_pos_iff.mpr hz)).mpr hDen

private theorem lsz_shell_kernel_tendsto (m s : ℝ) :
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem shell_bddMeasurable (m ε : ℝ) : lszShellKernel m ε ∈ BddMeasurable ℝ := by
  rw [mem_bddMeasurable]
  exact ⟨by unfold lszShellKernel; fun_prop, 1, lsz_shell_kernel_norm_le m ε⟩

/-- The amputated PVM multiplier converges in norm on each vector. -/
theorem lsz_strong_spectral_shell (P : ProjectionValuedMeasure ℝ H) (m : ℝ) (v : H) :
    Tendsto (fun ε => P.integral (lszShellKernel m ε) v)
      (𝓝[>] (0 : ℝ)) (𝓝 (P {m} v)) := by
  classical
  let f : ℝ → ℂ := ({m} : Set ℝ).indicator (1 : ℝ → ℂ)
  let d (ε s : ℝ) : ℂ := lszShellKernel m ε s - f s
  have hf : f ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    refine ⟨measurable_const.indicator (measurableSet_singleton m), 1, fun s => ?_⟩
    by_cases hs : s = m <;> simp [f, hs]
  have hd (ε : ℝ) : d ε ∈ BddMeasurable ℝ :=
    (BddMeasurable ℝ).sub_mem (shell_bddMeasurable m ε) hf
  have hStar (ε : ℝ) : (fun s => (starRingEnd ℂ) (d ε s)) ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    obtain ⟨hm, C, hC⟩ := mem_bddMeasurable.mp (hd ε)
    exact ⟨Complex.continuous_conj.measurable.comp hm, C, fun s => by simpa using hC s⟩
  let g (ε s : ℝ) : ℂ := (starRingEnd ℂ) (d ε s) * d ε s
  have hBound (ε s : ℝ) : ‖g ε s‖ ≤ 4 := by
    have hfBound : ‖f s‖ ≤ 1 := by by_cases hs : s = m <;> simp [f, hs]
    have hdBound : ‖d ε s‖ ≤ 2 := (norm_sub_le _ _).trans
      (by linarith [lsz_shell_kernel_norm_le m ε s])
    have h := mul_le_mul hdBound hdBound (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [show (4 : ℝ) = 2 * 2 by norm_num]
    simpa [g, norm_mul, Complex.norm_conj] using h
  have hg (ε : ℝ) : g ε ∈ BddMeasurable ℝ := by
    rw [mem_bddMeasurable]
    exact ⟨(mem_bddMeasurable.mp (hStar ε)).1.mul (mem_bddMeasurable.mp (hd ε)).1, 4, hBound ε⟩
  have hNorm (ε : ℝ) :
      ((‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2 : ℝ) : ℂ) =
        ∫ s, g ε s ∂(P.assoc v) := by
    have hDiff : P.integral (d ε) = P.integral (lszShellKernel m ε) - P {m} := by
      have hNote := P.integral_add (hd ε) hf
      have he : d ε + f = lszShellKernel m ε := by
        funext s
        exact sub_add_cancel _ _
      rw [he, show P.integral f = P {m} from P.integral_indicator (measurableSet_singleton m)]
        at hNote
      exact eq_sub_of_add_eq hNote.symm
    rw [← P.inner_integral (hg ε) v]
    change _ = ⟪v, P.integral ((fun s => (starRingEnd ℂ) (d ε s)) * d ε) v⟫_ℂ
    rw [P.integral_mul (hStar ε) (hd ε), P.integral_conj (hd ε)]
    change _ = ⟪v, (ContinuousLinearMap.adjoint (P.integral (d ε))) (P.integral (d ε) v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, hDiff]
    simp
  have hInt : Tendsto (fun ε => ∫ s, g ε s ∂(P.assoc v)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hDCT : Tendsto (fun ε => ∫ s, g ε s ∂(P.assoc v))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℂ) ∂(P.assoc v))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (4 : ℝ))
        ?_ ?_ (integrable_const _) ?_
      · exact Eventually.of_forall fun ε =>
          ((mem_bddMeasurable.mp (hg ε)).1).aestronglyMeasurable
      · exact Eventually.of_forall fun ε => Eventually.of_forall (hBound ε)
      · refine Eventually.of_forall fun s => ?_
        have h := (lsz_shell_kernel_tendsto m s).sub_const (f s)
        have h' : Tendsto (fun ε => d ε s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa [d, f] using h
        simpa [g] using ((Complex.continuous_conj.tendsto 0).comp h').mul h'
    simpa only [integral_zero] using hDCT
  have hSq := (Complex.continuous_re.tendsto 0).comp hInt
  have hSq' : Tendsto (fun ε => ‖P.integral (lszShellKernel m ε) v - P {m} v‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ← hNorm, Complex.ofReal_re, Complex.zero_re] using hSq
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hSq'

/-- Simultaneous two-sided amputation yields the bounded vertex between the mass projections. -/
theorem lsz_pvm_vertex_reduction {X : Type*} (F : Filter X)
    (P Q : ProjectionValuedMeasure ℝ H) (m n : ℝ) (ε η : X → ℝ)
    (hε : Tendsto ε F (𝓝[>] (0 : ℝ))) (hη : Tendsto η F (𝓝[>] (0 : ℝ)))
    (V : H →L[ℂ] H) (u v : H) :
    Tendsto (fun x =>
      ⟪P.integral (lszShellKernel m (ε x)) u, V (Q.integral (lszShellKernel n (η x)) v)⟫_ℂ)
      F (𝓝 ⟪P {m} u, V (Q {n} v)⟫_ℂ) := by
  exact ((lsz_strong_spectral_shell P m u).comp hε).inner
    ((V.continuous.tendsto _).comp ((lsz_strong_spectral_shell Q n v).comp hη))

end Coelestis.QuantumFieldTheory
