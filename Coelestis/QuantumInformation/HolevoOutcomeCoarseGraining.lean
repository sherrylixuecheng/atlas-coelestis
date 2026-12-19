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
  let P := ∑ i, p i
  let Q := ∑ i, q i
  have hQ : 0 < Q := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  have hWeight : ∑ i, q i / Q = 1 := by rw [← Finset.sum_div, div_self hQ.ne']
  have hRatio : (∑ i, (q i / Q) * (p i / q i)) = P / Q := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [(hq i).ne', hQ.ne'] <;> ring
  have h := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
    (w := fun i => q i / Q) (p := fun i => p i / q i)
    (fun i _ => div_nonneg (hq i).le hQ.le) hWeight
    (fun i _ => show 0 ≤ p i / q i from div_nonneg (hp i) (hq i).le)
  simp only [smul_eq_mul, hRatio] at h
  have hTerm (a b : ℝ) (hb : b ≠ 0) :
      b * (a / b * Real.log (a / b)) = a * (Real.log a - Real.log b) := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Real.log_div ha hb]
      field_simp [hb] <;> ring
  have hScaled := mul_le_mul_of_nonneg_left h hQ.le
  rw [hTerm P Q hQ.ne', Finset.mul_sum] at hScaled
  refine hScaled.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  calc
    Q * (q i / Q * (p i / q i * Real.log (p i / q i))) =
        q i * (p i / q i * Real.log (p i / q i)) := by
      rw [← mul_assoc, mul_comm Q, div_mul_cancel₀ _ hQ.ne']
    _ = _ := hTerm (p i) (q i) (hq i).ne'

/-- Discarding the within-block index decreases outcome relative entropy. -/
theorem holevo_coarse_grain_relative_entropy {κ ι : Type*}
    [Fintype κ] [Fintype ι] [Nonempty ι]
    (p q : κ → ι → ℝ) (hp : ∀ a i, 0 ≤ p a i) (hq : ∀ a i, 0 < q a i) :
    (∑ a, (∑ i, p a i) * (Real.log (∑ i, p a i) - Real.log (∑ i, q a i))) ≤
      ∑ a, ∑ i, p a i * (Real.log (p a i) - Real.log (q a i)) :=
  Finset.sum_le_sum fun a _ => holevo_log_sum (p a) (q a) (hp a) (hq a)

end Coelestis.QuantumInformation
