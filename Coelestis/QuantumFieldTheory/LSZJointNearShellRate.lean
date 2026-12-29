import Coelestis.QuantumFieldTheory.LSZJointSpectralGapRate

/-!
# QF-07 · Joint LSZ error from near-shell spectral mass

Split supplied joint spectral data into a punctured shell neighborhood
and its complement. The nearby contribution is bounded by its weighted
spectral mass, while the existing isolated-shell estimate applies to
the complement, which still contains the shell atom. Linear growth of
the weighted mass near the shell gives a square-root rate in the
largest imaginary width.

The joint spectral data and the near-shell growth condition are inputs.
The result leaves derivation of those data and their interpretation as
physical scattering matrix elements open.
Catalogue id: QF-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- Off-atom joint spectral points whose every coordinate is closer than δ
to its shell coordinate. -/
def lszPuncturedShell {ι : Type*} (m : ι → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {s | ∀ i, |s i - m i| < δ} \ {m}

private theorem punctured_shell_measurable {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (δ : ℝ) : MeasurableSet (lszPuncturedShell m δ) := by
  have hEq : {s : ι → ℝ | ∀ i, |s i - m i| < δ} =
      ⋂ i, {s : ι → ℝ | |s i - m i| < δ} := by
    ext s
    simp only [mem_setOf_eq, mem_iInter]
  unfold lszPuncturedShell
  rw [hEq]
  apply MeasurableSet.diff _ (measurableSet_singleton m)
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_Iio.preimage ((continuous_apply i).sub continuous_const).abs.measurable

/-- Even without a gap, the joint amputation error is bounded by the
weighted mass near the shell plus a far-shell width penalty. -/
theorem lsz_joint_near_shell_error {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m ε : ι → ℝ) (V : (ι → ℝ) → ℂ)
    (hV : Measurable V) (hInt : Integrable V μ) {δ εmax : ℝ}
    (hδ : 0 < δ) (hMax : 0 ≤ εmax) (hε : ∀ i, 0 < ε i) (hεmax : ∀ i, ε i ≤ εmax) :
    ‖(∫ s, V s * ∏ i, lszShellKernel (m i) (ε i) (s i) ∂μ) - μ.real {m} • V m‖ ≤
      (∫ s in lszPuncturedShell m δ, ‖V s‖ ∂μ) +
      (εmax / δ) * ∫ s, ‖V s‖ ∂μ := by
  classical
  let R := lszPuncturedShell m δ
  let ν := μ.restrict Rᶜ
  let F (s : ι → ℝ) := V s * ∏ i, lszShellKernel (m i) (ε i) (s i)
  have hR : MeasurableSet R := punctured_shell_measurable m δ
  have hFBound (s : ι → ℝ) : ‖F s‖ ≤ ‖V s‖ := by
    have hProd : ‖∏ i, lszShellKernel (m i) (ε i) (s i)‖ ≤ 1 := by
      refine (Finset.norm_prod_le Finset.univ _).trans ?_
      exact (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        (fun i _ => lsz_shell_kernel_norm_le (m i) (ε i) (s i))).trans_eq (by simp)
    change ‖V s * ∏ i, lszShellKernel (m i) (ε i) (s i)‖ ≤ ‖V s‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hProd
  have hFM : Measurable F := by
    unfold F
    apply hV.mul
    apply Finset.measurable_prod
    intro i _
    unfold lszShellKernel
    fun_prop
  have hFInt : Integrable F μ := hInt.norm.mono' hFM.aestronglyMeasurable
    (Filter.Eventually.of_forall hFBound)
  have hNear : ‖∫ s in R, F s ∂μ‖ ≤ ∫ s in R, ‖V s‖ ∂μ :=
    norm_integral_le_of_norm_le hInt.norm.restrict (Filter.Eventually.of_forall hFBound)
  have hAtom : ν.real {m} = μ.real {m} := by
    have hSub : ({m} : Set (ι → ℝ)) ⊆ Rᶜ := by
      apply Set.singleton_subset_iff.mpr
      simp [R, lszPuncturedShell]
    change ((μ.restrict Rᶜ) {m}).toReal = (μ {m}).toReal
    rw [Measure.restrict_eq_self μ hSub]
  have hSeparated : ∀ᵐ s ∂ν, s = m ∨ ∃ i, δ ≤ |s i - m i| := by
    filter_upwards [ae_restrict_mem (μ := μ) hR.compl] with s hs
    by_cases hEq : s = m
    · exact Or.inl hEq
    · right
      by_contra hNone
      push_neg at hNone
      exact hs ⟨hNone, by simpa only [mem_singleton_iff] using hEq⟩
  have hFar : ‖(∫ s, F s ∂ν) - μ.real {m} • V m‖ ≤
      (εmax / δ) * ∫ s, ‖V s‖ ∂μ := by
    have hLocal := lsz_joint_measure_shell_gap_rate ν m ε V hV hInt.restrict
      hδ hMax hε hεmax hSeparated
    rw [hAtom] at hLocal
    have hIntegral : (∫ s, ‖V s‖ ∂ν) ≤ ∫ s, ‖V s‖ ∂μ :=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun s => norm_nonneg (V s)) hInt.norm
    exact hLocal.trans (mul_le_mul_of_nonneg_left hIntegral (div_nonneg hMax hδ.le))
  change ‖(∫ s, F s ∂μ) - μ.real {m} • V m‖ ≤ _
  rw [← integral_add_compl hR hFInt, add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hNear hFar)

/-- Linear growth of punctured-shell spectral mass yields a square-root
bound in the maximal regularization width. -/
theorem lsz_joint_shell_sqrt_rate {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m ε : ι → ℝ) (V : (ι → ℝ) → ℂ)
    (hV : Measurable V) (hInt : Integrable V μ) {C εmax : ℝ}
    (hMax : 0 < εmax) (hε : ∀ i, 0 < ε i) (hεmax : ∀ i, ε i ≤ εmax)
    (hMass : ∀ δ : ℝ, 0 < δ →
      (∫ s in lszPuncturedShell m δ, ‖V s‖ ∂μ) ≤ C * δ) :
    ‖(∫ s, V s * ∏ i, lszShellKernel (m i) (ε i) (s i) ∂μ) - μ.real {m} • V m‖ ≤
      (C + ∫ s, ‖V s‖ ∂μ) * Real.sqrt εmax := by
  have hRadius : 0 < Real.sqrt εmax := Real.sqrt_pos.2 hMax
  have hBound := lsz_joint_near_shell_error μ m ε V hV hInt hRadius hMax.le hε hεmax
  have hRatio : εmax / Real.sqrt εmax = Real.sqrt εmax :=
    (div_eq_iff hRadius.ne').mpr (by simpa only [pow_two] using (Real.sq_sqrt hMax.le).symm)
  rw [hRatio] at hBound
  exact hBound.trans (by
    calc
      _ ≤ C * Real.sqrt εmax + Real.sqrt εmax * ∫ s, ‖V s‖ ∂μ :=
        add_le_add (hMass _ hRadius) le_rfl
      _ = _ := by ring)

end Coelestis.QuantumFieldTheory
