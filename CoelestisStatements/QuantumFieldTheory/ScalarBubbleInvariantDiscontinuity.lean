import CoelestisStatements.QuantumFieldTheory.ScalarBubbleHolomorphic
import CoelestisStatements.QuantumFieldTheory.ScalarBubblePhaseSpace

/-!
# QF-32 · Discontinuity in external invariant energy

An imaginary part ε of the external invariant induces the
parameter-dependent denominator regulator ε x (1−x). For positive ε the
two conjugate logarithms have cancelling real parts, leaving a bounded
argument difference. The integrated jump agrees in the limit with the
constant-width parameter jump and hence with the equal-mass two-body
phase-space factor. The starting amplitude is the analytic continuation
of the subtracted radial bubble.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

private noncomputable def bubbleSymmetricJump (y ε : ℝ) : ℂ :=
  Complex.log ⟨y, ε⟩ - Complex.log ⟨y, -ε⟩

private theorem bubble_symmetric_jump_arg (y ε : ℝ) (hε : 0 < ε) :
    bubbleSymmetricJump y ε =
      ((2 * Complex.arg (⟨y, ε⟩ : ℂ) : ℝ) : ℂ) * I := by
  sorry

private theorem bubble_symmetric_jump_norm (y ε : ℝ) (hε : 0 < ε) :
    ‖bubbleSymmetricJump y ε‖ ≤ 2 * Real.pi := by
  sorry

private theorem bubble_arg_approach (y : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => Complex.arg (⟨y, ε n⟩ : ℂ)) atTop
      (𝓝 (if y < 0 then Real.pi else if y = 0 then Real.pi / 2 else 0)) := by
  sorry

private theorem bubble_jump_approach (y : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => bubbleSymmetricJump y (ε n)) atTop
      (𝓝 ((↑(2 * (if y < 0 then Real.pi else if y = 0 then Real.pi / 2 else 0)) : ℂ) * I)) := by
  sorry

private theorem bubble_parameter_edge (m s ε x : ℝ) :
    scalarBubbleComplexDenominator m ⟨s, ε⟩ x =
      ⟨scalarBubbleDenominator m s x, -(ε * (x * (1 - x)))⟩ := by
  sorry

private theorem bubble_edge_integrable (m s ε : ℝ) (hm : 0 < m) (hε : ε ≠ 0) :
    IntegrableOn
      (fun x => Complex.log ((m ^ 2 : ℝ) : ℂ) -
        Complex.log (scalarBubbleComplexDenominator m ⟨s, ε⟩ x)) (Icc (0 : ℝ) 1) := by
  sorry

set_option maxHeartbeats 800000 in
/-- Upper-minus-lower boundary jump of the analytic bubble at external
invariant s, with arbitrary positive regulator sequence tending to zero. -/
theorem scalar_bubble_external_invariant_cut (m s : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 < s)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => scalarBubbleAnalytic m ⟨s, ε n⟩ - scalarBubbleAnalytic m ⟨s, -ε n⟩)
      atTop (𝓝 (((2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / s) : ℝ) : ℂ) * I)) := by
  sorry

/-- The jump in the external invariant at s = E² equals the
positive-energy two-body shell integral with the normalization of the
subtracted bubble. -/
theorem scalar_bubble_external_cut_eq_shell (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0)) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto (fun n =>
      scalarBubbleAnalytic m ⟨E ^ 2, ε n⟩ - scalarBubbleAnalytic m ⟨E ^ 2, -ε n⟩)
      atTop (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I)) := by
  sorry

end Coelestis.QuantumFieldTheory
