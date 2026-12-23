import Coelestis.QuantumInformation.HolevoMeasurement

/-! QI-09 · Basis probability and the unique one-dimensional signal. -/

set_option autoImplicit false
open ContinuousLinearMap Module
namespace Coelestis.QuantumInformation

example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (i : ι) :
    holevoBorn b (1 : E →L[ℂ] E) i = 1 := by
  simp [holevoBorn, b.inner_eq_one]

example (b : OrthonormalBasis Unit ℂ ℂ) :
    let ρ := (1 : ℂ →L[ℂ] ℂ)
    (∑ i, holevoBorn b ρ i = 1) ∧ quantumRelativeEntropy ρ ρ = 0 := by
  letI : IsScalarTower ℝ ℂ (ℂ →L[ℂ] ℂ) :=
    ⟨fun r c T => ContinuousLinearMap.ext fun x => smul_assoc r c (T x)⟩
  have ht : LinearMap.trace ℂ ℂ (1 : ℂ →L[ℂ] ℂ).toLinearMap = 1 := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp [b.inner_eq_one]
  have h := holevo_basis_measurement b (fun _ : Unit => (1 : ℝ))
    (fun _ => (1 : ℂ →L[ℂ] ℂ)) (fun _ => zero_le_one) (by simp)
    (fun _ => isStrictlyPositive_one) (fun _ => ht)
  exact ⟨h.1 (), quantumRelativeEntropy_self _⟩

/-- Distinct states: `A = 1` against `B = (1/2) • 1`. Known answer: the Born weight of `B` is
`1/2`, and the basis data-processing inequality gives `log 2 ≤ D(A ‖ B)`. -/
example (b : OrthonormalBasis Unit ℂ ℂ) :
    holevoBorn b ((2⁻¹ : ℝ) • (1 : ℂ →L[ℂ] ℂ)) () = 2⁻¹ ∧
      Real.log 2 ≤ quantumRelativeEntropy (1 : ℂ →L[ℂ] ℂ) ((2⁻¹ : ℝ) • 1) := by
  have hB : IsStrictlyPositive ((2⁻¹ : ℝ) • (1 : ℂ →L[ℂ] ℂ)) :=
    IsStrictlyPositive.smul (by norm_num) isStrictlyPositive_one
  have hBorn : holevoBorn b ((2⁻¹ : ℝ) • (1 : ℂ →L[ℂ] ℂ)) () = 2⁻¹ := by
    have hn : (b ()).re * (b ()).re + (b ()).im * (b ()).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, b.orthonormal.1 ()]
      norm_num
    simp [holevoBorn]
    linear_combination (2⁻¹ : ℝ) * hn
  have h1 : holevoBorn b (1 : ℂ →L[ℂ] ℂ) () = 1 := by
    simp [holevoBorn, b.inner_eq_one]
  refine ⟨hBorn, ?_⟩
  have h := holevo_basis_dpi b 1 _ isStrictlyPositive_one hB
  simpa [h1, hBorn, Real.log_inv] using h

end Coelestis.QuantumInformation
