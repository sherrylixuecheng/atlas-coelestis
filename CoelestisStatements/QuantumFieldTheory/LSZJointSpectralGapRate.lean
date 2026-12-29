import CoelestisStatements.QuantumFieldTheory.LSZJointMeasureAtom

/-!
# QF-07 · Finite-width error for isolated joint LSZ spectral data

In a supplied joint spectral representation, each signed external offset
is regularized by an imaginary width εᵢ > 0. The full shell atom has
multiplier exactly one. If almost every other spectral point is separated
from the shell by at least δ > 0 in at least one coordinate, then that
factor suppresses the product by at least one power of the maximal width.
The other factors are bounded by one. Integrating gives an error of at
most (εmax/δ) times the L¹ norm of the supplied vertex.

This is a quantitative bound for existing spectral data. The derivation
of that data from the interacting time-ordered correlator and its
identification with scattering matrix elements remain separate.
Catalogue id: QF-07. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter MeasureTheory Set
open scoped BigOperators

/-- The norm of an external-shell multiplier is bounded by width over the off-shell gap. -/
theorem lsz_shell_kernel_norm_le_of_gap {m s ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hGap : δ ≤ |s - m|) :
    ‖lszShellKernel m ε s‖ ≤ ε / δ := by
  sorry

/-- An isolated full shell has a joint finite-width amputation error bound. -/
theorem lsz_joint_measure_shell_gap_rate {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) (m ε : ι → ℝ) (V : (ι → ℝ) → ℂ)
    (hV : Measurable V) (hInt : Integrable V μ) {δ εmax : ℝ}
    (hδ : 0 < δ) (hMax : 0 ≤ εmax) (hε : ∀ i, 0 < ε i) (hεmax : ∀ i, ε i ≤ εmax)
    (hSep : ∀ᵐ s ∂μ, s = m ∨ ∃ i, δ ≤ |s i - m i|) :
    ‖(∫ s, V s * ∏ i, lszShellKernel (m i) (ε i) (s i) ∂μ) - μ.real {m} • V m‖ ≤
      (εmax / δ) * ∫ s, ‖V s‖ ∂μ := by
  sorry

end Coelestis.QuantumFieldTheory
