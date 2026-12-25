import Coelestis.QuantumFieldTheory.GoldstoneSpectralAtom

/-! Tests for `GoldstoneSpectralAtom` (QF-11).

Witness: the spectral measure `μ = δ₀ + δ₁` has a massless atom and a massive atom at `s = 1`.
The cross density `w = 3·𝟙_{0}` vanishes on the massive atom, so the mass-weighted density
`s·w(s)` is zero and the Ward condition holds, while `μ` itself is not concentrated at `0`.
Known answers: `μ.real {0} = 1`, the Ward pairing `∫ w dμ = 3`, and for the test kernel
`f(s) = s + 2` the integral `∫ f w dμ = f(0) w(0) + f(1) w(1) = 6`, which matches the massless
sampling formula `μ.real {0} • (f 0 * w 0)`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Set
open scoped NNReal

private noncomputable def gμ : Measure ℝ≥0 := Measure.dirac 0 + Measure.dirac 1

private instance : IsFiniteMeasure gμ := by
  unfold gμ; infer_instance

private noncomputable def gw : ℝ≥0 → ℂ := fun s => if s = 0 then 3 else 0

private lemma weighted_zero : (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * gw s) = 0 := by
  funext s
  by_cases hs : s = 0 <;> simp [gw, hs]

private lemma g_weighted : Integrable (fun s : ℝ≥0 => ((s : ℝ) : ℂ) * gw s) gμ := by
  rw [weighted_zero]; exact integrable_zero _ _ _

private lemma g_ward :
    ∀ A : Set ℝ≥0, MeasurableSet A → (∫ s in A, ((s : ℝ) : ℂ) * gw s ∂gμ) = 0 := by
  intro A _
  rw [weighted_zero]
  simp

private lemma g_integrable (f : ℝ≥0 → ℂ) : Integrable f (Measure.dirac (0 : ℝ≥0)) ∧
    Integrable f (Measure.dirac (1 : ℝ≥0)) :=
  ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩

/-- Known answer: the Ward pairing is `3`. -/
private lemma g_pairing : (∫ s, gw s ∂gμ) = 3 := by
  rw [gμ, integral_add_measure (g_integrable gw).1 (g_integrable gw).2,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp [gw]

/-- Known answer: the massless atom has weight `1`. -/
example : gμ.real {0} = 1 := by
  simp [gμ, measureReal_def]

/-- Witness of the support theorem on the two-atom measure. -/
example : gw =ᵐ[gμ] ({0} : Set ℝ≥0).indicator gw :=
  goldstone_ward_support gμ gw g_weighted g_ward

/-- Witness of the sampling formula: both sides equal `6`. -/
example : (∫ s, ((s : ℝ) + 2 : ℂ) * gw s ∂gμ) = 6 ∧
    (∫ s, ((s : ℝ) + 2 : ℂ) * gw s ∂gμ) = gμ.real {0} • ((((0 : ℝ≥0) : ℝ) + 2 : ℂ) * gw 0) := by
  refine ⟨?_, goldstone_ward_massless_integral gμ gw (fun s => ((s : ℝ) + 2 : ℂ)) g_weighted g_ward⟩
  rw [gμ, integral_add_measure (g_integrable _).1 (g_integrable _).2,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  simp [gw]
  norm_num

/-- Witness: the nonzero Ward pairing forces a massless atom with nonzero cross weight. -/
example : 0 < gμ {0} ∧ gw 0 ≠ 0 :=
  goldstone_massless_atom_of_nonzero_pairing gμ gw g_weighted g_ward
    (by rw [g_pairing]; norm_num)

end Coelestis.QuantumFieldTheory
