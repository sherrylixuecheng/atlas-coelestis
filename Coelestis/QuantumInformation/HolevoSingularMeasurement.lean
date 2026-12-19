import Coelestis.QuantumInformation.HolevoMeasurement
import Coelestis.QuantumInformation.HolevoOutcomeCoarseGraining
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

/-!
# QI-09 · Singular signals and grouped projective measurements

Apply the faithful bound and classical log-sum before removing the same
identity shift from both operators. AxQMLib supplies the quantum limit.
A zero reference block also has zero signal mass by support inclusion,
so its regularized contribution vanishes identically.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
  [Fintype κ] [Fintype ι] [Nonempty ι]

noncomputable def holevoBlock (b : OrthonormalBasis (κ × ι) ℂ E)
    (T : E →L[ℂ] E) (k : κ) : ℝ := ∑ j : ι, holevoBorn b T (k,j)

/-- Grouped outcomes preserve the finite branch of relative entropy. -/
theorem holevo_block_support (b : OrthonormalBasis (κ × ι) ℂ E) (A B : E →L[ℂ] E)
    (hB : B.IsPositive) (h : A.HasSupportLE B) (k : κ)
    (hz : holevoBlock b B k = 0) : holevoBlock b A k = 0 := by
  have hn (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ holevoBorn b B (k,j) :=
    hB.re_inner_nonneg_right _
  apply Finset.sum_eq_zero
  intro j hj
  have hb : B (b (k,j)) = 0 := apply_eq_zero_of_re_inner_self_eq_zero
    (nonneg_iff_isPositive.mpr hB) ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz j hj)
  simp [holevoBorn, h.apply_eq_zero hb]

/-- Data processing for a grouped basis measurement without faithfulness. -/
theorem holevo_singular_blocks (b : OrthonormalBasis (κ × ι) ℂ E) (A B : E →L[ℂ] E)
    (hA : A.IsPositive) (hB : B.IsPositive) (h : A.HasSupportLE B) :
    (∑ k, holevoBlock b A k * (Real.log (holevoBlock b A k) - Real.log (holevoBlock b B k))) ≤
      quantumRelativeEntropy A B := by
  let S := fun (T : E →L[ℂ] E) (ε : ℝ) => T + (ε : ℂ) • (1 : E →L[ℂ] E)
  have shift (T : E →L[ℂ] E) (ε : ℝ) (i : κ × ι) :
      holevoBorn b (S T ε) i = holevoBorn b T i + ε := by
    simp [holevoBorn, S, inner_add_right, inner_smul_right_eq_smul, inner_smul_real_right, b.inner_eq_one]
  have block (T : E →L[ℂ] E) (ε : ℝ) (k : κ) :
      holevoBlock b (S T ε) k = holevoBlock b T k + Fintype.card ι * ε := by
    simp only [holevoBlock, shift, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have lim (k : κ) :
      Tendsto (fun ε : ℝ => holevoBlock b (S A ε) k *
        (Real.log (holevoBlock b (S A ε) k) - Real.log (holevoBlock b (S B ε) k)))
        (𝓝[>] 0) (𝓝 (holevoBlock b A k *
          (Real.log (holevoBlock b A k) - Real.log (holevoBlock b B k)))) := by
    simp only [block]
    by_cases hz : holevoBlock b B k = 0
    · simp [hz, holevo_block_support b A B hB h k hz]
    let c := (Fintype.card ι : ℝ)
    have ht (x : ℝ) : Tendsto (fun ε : ℝ => x + c * ε) (𝓝[>] 0) (𝓝 x) := by
      have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := x)).add (hi.const_mul c)
    have u := (Real.continuous_mul_log.tendsto (holevoBlock b A k)).comp (ht (holevoBlock b A k))
    have v := (ht (holevoBlock b A k)).mul
      ((Real.continuousAt_log hz).tendsto.comp (ht (holevoBlock b B k)))
    simpa only [Function.comp_def, c, mul_sub] using u.sub v
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum Finset.univ fun k _ => lim k)
    (tendsto_quantumRelativeEntropy_add_smul_one hA.isSelfAdjoint hB.isSelfAdjoint h) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have pos (T : E →L[ℂ] E) (ht : T.IsPositive) : IsStrictlyPositive (S T ε) := by
    unfold S
    rw [Complex.coe_smul]
    exact isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr ht) he
  have prob (T : E →L[ℂ] E) (ht : T.IsPositive) (i : κ × ι) :
      0 < holevoBorn b (S T ε) i := by
    rw [shift]
    exact add_pos_of_nonneg_of_pos (ht.re_inner_nonneg_right _) he
  have H := holevo_basis_dpi b _ _ (pos A hA) (pos B hB)
  rw [Fintype.sum_prod_type] at H
  exact (holevo_coarse_grain_relative_entropy
    (fun k j => holevoBorn b (S A ε) (k,j)) (fun k j => holevoBorn b (S B ε) (k,j))
    (fun k j => (prob A hA _).le) (fun k j => prob B hB _)).trans H

end Coelestis.QuantumInformation
