import Coelestis.Plasma.WoltjerInfiniteSpectralGap

set_option autoImplicit false

namespace Coelestis.Plasma

private def exampleWeight (i : ℕ) : ℝ := if i = 0 then 2 else -1

private def exampleAmplitude (i : ℕ) : ℝ := if i = 0 then 2 else if i = 1 then 3 else 0

private theorem exampleAmplitude_zero {i : ℕ} (hi : i ∉ Finset.range 2) :
    exampleAmplitude i = 0 := by
  rw [Finset.mem_range] at hi
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [exampleAmplitude, h0, h1]

-- The hypotheses hold on an infinite index set with signed weights.
example :
    (0 : ℝ) < 2 ∧ (∀ i, exampleWeight i ≤ 2) ∧ (∀ i, |exampleWeight i| ≤ 2) ∧
      {i | (2 : ℝ) / 2 ≤ exampleWeight i}.Finite ∧
      Summable (fun i ↦ exampleAmplitude i ^ 2) := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> norm_num [exampleWeight, hi]
  · intro i
    by_cases hi : i = 0 <;> norm_num [exampleWeight, hi]
  · apply (Set.finite_singleton (0 : ℕ)).subset
    intro i hi
    by_contra h
    have hne : i ≠ 0 := by simpa using h
    norm_num [exampleWeight, hne] at hi
  · apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro i hi
    simp [exampleAmplitude_zero hi]

-- The signed helicity is negative even though the energy is positive.
example :
    (∑' i, exampleWeight i * exampleAmplitude i ^ 2) = -1 ∧
      (∑' i, exampleAmplitude i ^ 2) = 13 := by
  constructor
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · norm_num [Finset.sum_range_succ, exampleWeight, exampleAmplitude]
    · intro i hi
      simp [exampleAmplitude_zero hi]
  · rw [tsum_eq_sum (s := Finset.range 2)]
    · norm_num [Finset.sum_range_succ, exampleAmplitude]
    · intro i hi
      simp [exampleAmplitude_zero hi]

end Coelestis.Plasma
