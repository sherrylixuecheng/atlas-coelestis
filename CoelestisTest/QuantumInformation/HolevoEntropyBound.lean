import Coelestis.QuantumInformation.HolevoEntropyBound

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (ha : A.IsDensityOp) :
    ∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) * quantumRelativeEntropy A
      (∑ j : Fin 2, (if j = 0 then (1 : ℝ) else 0) • A) = 0 := by
  have h := holevo_average_entropy (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
    (fun i => by split <;> norm_num) (by simp) (fun _ => A) (fun _ => ha)
  simpa [Fin.sum_univ_two] using h

-- A single classical label and a detector with an impossible second outcome.
-- Exercise the entropy inequality with a genuinely singular POVM effect.
example :
    let M := fun k : Fin 2 => if k = 0 then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0
    let A : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1) := 1
    (∑ k, holevoOutcome M A k *
      (Real.log (holevoOutcome M A k) - Real.log (holevoOutcome M A k))) ≤ 0 ∧
      holevoOutcome M A 1 = 0 := by
  intro M A
  have hm (k) : (M k).PosSemidef := by
    unfold M
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have ha : A.IsDensityOp := by
    refine ⟨ContinuousLinearMap.isPositive_one, ?_⟩
    change LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 1)) 1 = 1
    simp [LinearMap.trace_one]
  constructor
  · have h := holevo_information_le_entropy_difference M hm (by simp [M])
      (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (by simp)
      (fun _ => A) (fun _ => ha)
    simpa only [Fintype.sum_unique, one_mul, one_smul, sub_self, mul_zero,
      Finset.sum_const_zero] using h
  · rw [holevo_outcome_trace M hm]
    simp [M]

end Coelestis.QuantumInformation
