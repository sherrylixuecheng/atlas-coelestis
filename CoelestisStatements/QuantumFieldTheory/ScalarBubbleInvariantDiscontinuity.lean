import CoelestisStatements.QuantumFieldTheory.ScalarBubbleHolomorphic
import CoelestisStatements.QuantumFieldTheory.ScalarBubblePhaseSpace
import CoelestisStatements.QuantumFieldTheory.UnequalMassBubbleCut

/-!
# QF-32 · Discontinuity in external invariant energy

An imaginary part ε of the external invariant induces the
parameter-dependent denominator regulator ε x (1−x). For positive ε the
two conjugate logarithms have cancelling real parts, leaving a bounded
argument difference. The integrated jump agrees in the limit with the
constant-width parameter jump and hence with the equal-mass two-body
phase-space factor. The starting amplitude is the analytic continuation
of the subtracted radial bubble.
Human route: Cutkosky's cutting rule,
https://doi.org/10.1103/PhysRevLett.10.132.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

private noncomputable def bubbleSymmetricJump (y ε : ℝ) : ℂ :=
  Complex.log ⟨y, ε⟩ - Complex.log ⟨y, -ε⟩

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

theorem scalar_bubble_cut_phase_space_positive (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (hk : 0 < k) :
    0 < twoBodyCutAngularIntegral k e₁ e₂
      (deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
        Real.sqrt (r ^ 2 + m ^ 2) - E) k) := by
  sorry

theorem scalar_bubble_cut_limit_coefficient_ne_zero (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (hk : 0 < k) :
    ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂
      (deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
        Real.sqrt (r ^ 2 + m ^ 2) - E) k) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  sorry

theorem scalar_bubble_external_cut_nontrivial (m E k e₁ e₂ : ℝ)
    (hm : 0 < m) (hE : 2 * m < E) (h : cutkoskyTwoBodyShell m m E k e₁ e₂)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hLim : Tendsto ε atTop (𝓝 0))
    (hk : 0 < k) :
    let g := deriv (fun r : ℝ => Real.sqrt (r ^ 2 + m ^ 2) +
      Real.sqrt (r ^ 2 + m ^ 2) - E) k
    Tendsto (fun n => scalarBubbleAnalytic m ⟨E ^ 2, ε n⟩ -
      scalarBubbleAnalytic m ⟨E ^ 2, -ε n⟩) atTop
      (𝓝 ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I)) ∧
      ((((4 * Real.pi) ^ 2 * twoBodyCutAngularIntegral k e₁ e₂ g : ℝ) : ℂ) * I) ≠ 0 := by
  sorry

theorem scalar_bubble_unequal_mass_threshold_assembly (m₁ m₂ s : ℝ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (unequalBubbleDiscLimit m₁ m₂ s)) ∧
      Continuous (unequalBubbleDiscLimit m₁ m₂) := by
  sorry

theorem scalar_bubble_unequal_mass_cut_density_positive
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    0 < unequalCutDensity m₁ m₂ (Real.sqrt s) := by
  sorry

theorem scalar_bubble_unequal_mass_above_threshold_nonzero
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    unequalBubbleDiscLimit m₁ m₂ s ≠ 0 := by
  sorry

theorem scalar_bubble_equal_mass_unequal_route_agreement
    (m s : ℝ) (hm : 0 < m) (hs : 4 * m ^ 2 < s) :
    unequalBubbleDiscLimit m m s =
      ((-(2 * Real.pi * Real.sqrt (1 - 4 * m ^ 2 / s)) : ℝ) : ℂ) * Complex.I := by
  sorry

/-! The unequal-mass Feynman-parameter boundary value and the two-body
phase-space route have the same closed-form coefficient above threshold. -/
theorem scalar_bubble_unequal_mass_disc_eq_cut_density
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    unequalBubbleDiscLimit m₁ m₂ s =
      (-4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ) := by
  sorry

theorem scalar_bubble_unequal_mass_disc_re_zero
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    (unequalBubbleDiscLimit m₁ m₂ s).re = 0 := by
  sorry

theorem scalar_bubble_unequal_mass_disc_im_negative
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    (unequalBubbleDiscLimit m₁ m₂ s).im < 0 := by
  sorry

theorem scalar_bubble_unequal_mass_disc_pure_negative_imaginary
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    (unequalBubbleDiscLimit m₁ m₂ s).re = 0 ∧
      (unequalBubbleDiscLimit m₁ m₂ s).im < 0 := by
  sorry

/-! Parent-level unequal-mass cutting statement: above the two-particle
threshold the boundary-value discontinuity converges to the Cutkosky density
and that coefficient is genuinely nonzero.  This is the finite-dimensional
one-loop assembly corresponding to the human cutting-rule route cited above. -/
theorem scalar_bubble_unequal_mass_cut_nontrivial
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (-(4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) ∧
      unequalBubbleDiscLimit m₁ m₂ s ≠ 0 := by
  sorry

/-! The Cutkosky limit and its sign information form one physical
signature: above threshold the discontinuity is a nonzero, purely negative
imaginary multiple of the positive phase-space density. -/
theorem scalar_bubble_unequal_mass_cut_physical_signature
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : (m₁ + m₂) ^ 2 < s) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0)
      (𝓝 (-(4 : ℂ) * I * (unequalCutDensity m₁ m₂ (Real.sqrt s) : ℂ))) ∧
      (unequalBubbleDiscLimit m₁ m₂ s).re = 0 ∧
      (unequalBubbleDiscLimit m₁ m₂ s).im < 0 ∧
      unequalBubbleDiscLimit m₁ m₂ s ≠ 0 := by
  sorry

/-! The complementary branch of the normal-threshold assembly. -/
theorem scalar_bubble_unequal_mass_cut_vanishes_at_or_below_threshold
    (m₁ m₂ s : ℝ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hs : s ≤ (m₁ + m₂) ^ 2) :
    Tendsto (unequalBubbleJump m₁ m₂ s) (𝓝[>] 0) (𝓝 0) ∧
      unequalBubbleDiscLimit m₁ m₂ s = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
