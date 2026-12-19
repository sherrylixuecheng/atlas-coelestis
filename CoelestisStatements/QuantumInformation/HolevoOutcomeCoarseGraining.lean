import Mathlib

/-!
# QI-09 · Coarse-graining the refined outcomes of a measurement

A fine outcome is a pair consisting of a recorded outcome and a
within-block basis index. Grouping the within-block outcomes cannot
increase the classical relative entropy of the outcome distributions,
including when signal probabilities vanish. The reference fine
distribution is strictly positive. Apply Jensen to x log x with
normalized reference weights in each block. This supplies the
classical grouping step of a Naimark-dilation proof; the quantum
relative entropy of singular dilated signals needs a separate argument.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

open scoped BigOperators
open Set

/-- Log-sum inequality with a nonnegative signal and strictly positive reference. -/
theorem holevo_log_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) :
    (∑ i, p i) * (Real.log (∑ i, p i) - Real.log (∑ i, q i)) ≤
      ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  sorry

/-- Discarding the within-block index decreases outcome relative entropy. -/
theorem holevo_coarse_grain_relative_entropy {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι]
    (p q : κ → ι → ℝ) (hp : ∀ a i, 0 ≤ p a i) (hq : ∀ a i, 0 < q a i) :
    (∑ a, (∑ i, p a i) * (Real.log (∑ i, p a i) - Real.log (∑ i, q a i))) ≤
      ∑ a, ∑ i, p a i * (Real.log (p a i) - Real.log (q a i)) := by
  sorry

end Coelestis.QuantumInformation
