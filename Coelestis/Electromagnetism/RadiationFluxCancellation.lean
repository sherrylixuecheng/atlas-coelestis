import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# EL-54 (scoped result for EL-45) · Outgoing Lorentz reciprocity flux

For complex phasors on an enclosing sphere, the normal flux pairs each
`n × E` with the other magnetic field. Subtract the common impedance times
`H` from each `n × E`. The leading symmetric bilinear terms cancel exactly.
For fields expressed in unit-sphere coordinates, take both magnetic fields
multiplied by the radius and both radiation residuals multiplied by the radius.
Uniform component bounds on the scaled magnetic fields and vanishing uniform
bounds on the scaled residuals force the integrated flux to vanish. The
boundary-to-source equality is supplied as an input, standing for the
divergence theorem and the compact support of the sources. The upper bound
on the scaled magnetic field is assumed separately.
-/

open Filter MeasureTheory Matrix
open scoped Topology

set_option autoImplicit false

namespace Coelestis.Electromagnetism

/-- The impedance terms in the normal reciprocity flux cancel without conjugation. -/
theorem reciprocity_radiation_cancellation (n E₁ H₁ E₂ H₂ : Fin 3 → ℂ) (Z : ℂ) :
    n ⬝ᵥ (E₁ ⨯₃ H₂ - E₂ ⨯₃ H₁) =
      (n ⨯₃ E₁ - Z • H₁) ⬝ᵥ H₂ - (n ⨯₃ E₂ - Z • H₂) ⬝ᵥ H₁ := by
  rw [dotProduct_sub, ← triple_product_permutation H₂ n E₁,
    ← triple_product_permutation H₁ n E₂]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm H₂ (n ⨯₃ E₁), dotProduct_comm H₁ (n ⨯₃ E₂),
    dotProduct_comm H₂ H₁]
  ring

/-- With the radiating boundary flux represented by the scaled residual pairs,
the constant source pairing is zero. The angular measure has unit mass, with
the fixed sphere area factor absorbed into the source pairing. -/
theorem reciprocity_source_eq_zero_of_radiation_bounds
    {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (B₁ B₂ R₁ R₂ : ℝ → S → Fin 3 → ℂ) (C : ℝ) (ε : ℝ → ℝ) (source : ℂ)
    (hε : Tendsto ε atTop (𝓝 0))
    (hBound : ∀ᶠ r in atTop, ∀ s j, ‖B₁ r s j‖ ≤ C ∧ ‖B₂ r s j‖ ≤ C ∧
      ‖R₁ r s j‖ ≤ ε r ∧ ‖R₂ r s j‖ ≤ ε r)
    (hBoundary : ∀ᶠ r in atTop, source =
      ∫ s, R₁ r s ⬝ᵥ B₂ r s - R₂ r s ⬝ᵥ B₁ r s ∂μ) :
    source = 0 := by
  have hnorm : ∀ᶠ r in atTop, ‖source‖ ≤ 6 * (ε r * C) := by
    filter_upwards [hBound, hBoundary] with r hb heq
    rw [heq]
    have hpoint (s : S) : ‖R₁ r s ⬝ᵥ B₂ r s - R₂ r s ⬝ᵥ B₁ r s‖ ≤ 6 * (ε r * C) := by
      have hterm (R B : Fin 3 → ℂ) (hR : ∀ j, ‖R j‖ ≤ ε r) (hB : ∀ j, ‖B j‖ ≤ C) :
          ‖R ⬝ᵥ B‖ ≤ 3 * (ε r * C) := by
        unfold dotProduct
        calc
          ‖∑ j, R j * B j‖ ≤ ∑ j, ‖R j * B j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 3, ε r * C := Finset.sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul (hR j) (hB j) (norm_nonneg _) ((norm_nonneg _).trans (hR j))
          _ = _ := by simp
      calc
        _ ≤ ‖R₁ r s ⬝ᵥ B₂ r s‖ + ‖R₂ r s ⬝ᵥ B₁ r s‖ := norm_sub_le _ _
        _ ≤ _ := by
          have h1 := hterm (R₁ r s) (B₂ r s) (fun j => (hb s j).2.2.1) (fun j => (hb s j).2.1)
          have h2 := hterm (R₂ r s) (B₁ r s) (fun j => (hb s j).2.2.2) (fun j => (hb s j).1)
          linarith
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hpoint)
  have ht : Tendsto (fun r => 6 * (ε r * C)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hε.mul tendsto_const_nhds)
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht hnorm) (norm_nonneg _))

end Coelestis.Electromagnetism
