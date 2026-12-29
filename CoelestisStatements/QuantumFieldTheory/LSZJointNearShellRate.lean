import CoelestisStatements.QuantumFieldTheory.LSZJointSpectralGapRate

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

/-- Even without a gap, the joint amputation error is bounded by the
weighted mass near the shell plus a far-shell width penalty. -/
theorem lsz_joint_near_shell_error {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m ε : ι → ℝ) (V : (ι → ℝ) → ℂ)
    (hV : Measurable V) (hInt : Integrable V μ) {δ εmax : ℝ}
    (hδ : 0 < δ) (hMax : 0 ≤ εmax) (hε : ∀ i, 0 < ε i) (hεmax : ∀ i, ε i ≤ εmax) :
    ‖(∫ s, V s * ∏ i, lszShellKernel (m i) (ε i) (s i) ∂μ) - μ.real {m} • V m‖ ≤
      (∫ s in lszPuncturedShell m δ, ‖V s‖ ∂μ) +
      (εmax / δ) * ∫ s, ‖V s‖ ∂μ := by
  sorry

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
  sorry

end Coelestis.QuantumFieldTheory
