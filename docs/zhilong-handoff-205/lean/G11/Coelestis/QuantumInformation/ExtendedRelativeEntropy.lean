import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful
import Mathlib.Data.EReal.Operations

/-!
# QI-19 · Joint convexity of the extended-valued relative entropy

The imported real-valued relative entropy agrees with the physical one only when `ker σ ≤ ker ρ`.
Here it is extended by `⊤` off that branch. For strictly positive weights joint convexity then
holds for all positive operators: if one component has incompatible support the right side is `⊤`,
and otherwise the imported support-restricted theorem applies.

The logarithmic values of the imported real formula at zero show that the support hypothesis there
is needed: `diagonal_support_defect` is the scalar form of the counterexample
`ρ₁ = ρ₂ = σ₁ = |0⟩⟨0|`, `σ₂ = |1⟩⟨1|`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open ContinuousLinearMap
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]

/-- Relative entropy with value `⊤` when the support condition fails. -/
noncomputable def extendedRelativeEntropy (ρ σ : E →L[ℂ] E) : EReal :=
  if ρ.HasSupportLE σ then ((quantumRelativeEntropy ρ σ : ℝ) : EReal) else ⊤

private lemma extendedRelativeEntropy_ne_bot (ρ σ : E →L[ℂ] E) :
    extendedRelativeEntropy ρ σ ≠ ⊥ := by
  unfold extendedRelativeEntropy
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

private lemma pos_mul_ne_bot {t : ℝ} (ht : 0 < t) {x : EReal} (hx : x ≠ ⊥) :
    (t : EReal) * x ≠ ⊥ := by
  induction x with
  | bot => exact absurd rfl hx
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  | top => rw [EReal.coe_mul_top_of_pos ht]; exact top_ne_bot

/-- Joint convexity in `(-∞, ⊤]` with no support hypothesis. -/
theorem extendedRelativeEntropy_jointly_convex {ρ₁ ρ₂ σ₁ σ₂ : E →L[ℂ] E}
    (hρ₁ : ρ₁.IsPositive) (hρ₂ : ρ₂.IsPositive) (hσ₁ : σ₁.IsPositive) (hσ₂ : σ₂.IsPositive)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t + s = 1) :
    extendedRelativeEntropy (t • ρ₁ + s • ρ₂) (t • σ₁ + s • σ₂) ≤
      (t : EReal) * extendedRelativeEntropy ρ₁ σ₁ +
        (s : EReal) * extendedRelativeEntropy ρ₂ σ₂ := by
  by_cases h₁ : ρ₁.HasSupportLE σ₁
  · by_cases h₂ : ρ₂.HasSupportLE σ₂
    · have hSupport : (t • ρ₁ + s • ρ₂).HasSupportLE (t • σ₁ + s • σ₂) := by
        have h := hasSupportLE_sum_smul (Finset.univ : Finset (Fin 2))
          (ρ := ![ρ₁, ρ₂]) (σ := ![σ₁, σ₂]) (w := ![t, s])
          (by intro k _; fin_cases k <;> simpa) (by intro k _; fin_cases k <;> simpa)
          (by intro k _; fin_cases k <;> simp [ht.le, hs.le])
        simpa [Fin.sum_univ_two] using h
      have hReal := quantumRelativeEntropy_jointly_convex_of_hasSupportLE
        hρ₁ hρ₂ hσ₁ hσ₂ h₁ h₂ ht.le hs.le hts
      simp only [extendedRelativeEntropy, if_pos h₁, if_pos h₂, if_pos hSupport]
      exact_mod_cast hReal
    · have hTop : extendedRelativeEntropy ρ₂ σ₂ = ⊤ := if_neg h₂
      rw [hTop, EReal.coe_mul_top_of_pos hs,
        EReal.add_top_of_ne_bot (pos_mul_ne_bot ht (extendedRelativeEntropy_ne_bot ρ₁ σ₁))]
      exact le_top
  · have hTop : extendedRelativeEntropy ρ₁ σ₁ = ⊤ := if_neg h₁
    rw [hTop, EReal.coe_mul_top_of_pos ht,
      EReal.top_add_of_ne_bot (pos_mul_ne_bot hs (extendedRelativeEntropy_ne_bot ρ₂ σ₂))]
    exact le_top

/-- The total real formula on diagonal weights violates midpoint convexity without the support
condition: both components evaluate to zero and the mixture to `log 2`. -/
theorem diagonal_support_defect :
    2⁻¹ * (1 * (Real.log 1 - Real.log 1)) + 2⁻¹ * (1 * (Real.log 1 - Real.log 0)) <
      1 * (Real.log 1 - Real.log (2⁻¹ * 1 + 2⁻¹ * 0)) := by
  have hPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hHalf : Real.log (2⁻¹ * 1 + 2⁻¹ * 0) = -Real.log 2 := by
    rw [mul_zero, add_zero, mul_one, Real.log_inv]
  rw [hHalf, Real.log_one, Real.log_zero]
  linarith

end Coelestis.QuantumInformation
