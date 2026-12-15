import Coelestis.Organic.PericyclicCorrelation

/-!
# OR-03 · Witnesses and known answers for the finite electrocyclic model

The constant unit vector with identity symmetry witnesses the branch assumptions. The
disrotatory HOMO maps to orbital index 2, and linear state energies crossing at 1/2 with
unit coupling have gap 2 there.
-/

namespace CoelestisTest.Organic

open Coelestis.Organic Coelestis.ExcitedStates Set

example :
    ∃ (symmetry : ℝ →L[ℝ] ℝ) (branch sign : ℝ → ℝ),
      ContinuousOn branch (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ‖branch t‖ = 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, sign t = 1 ∨ sign t = -1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, symmetry (branch t) = sign t • branch t) := by
  refine ⟨ContinuousLinearMap.id ℝ ℝ, fun _ => 1, fun _ => 1,
    continuousOn_const, ?_, ?_, ?_⟩
  · intro t ht
    simp
  · intro t ht
    exact Or.inl rfl
  · intro t ht
    simp

example : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide

example :
    butadieneCorrelationSign true = ![false, true, false, true] ∧
      cyclobuteneCorrelationSign true = ![true, false, true, false] ∧
      butadieneCorrelationSign false = ![true, false, true, false] ∧
      cyclobuteneCorrelationSign false = ![true, true, false, false] := by
  decide

example :
    ∃ t ∈ Ioo (0 : ℝ) 1, t = 1 - t ∧
      realUpper t 1 (1 - t) - realLower t 1 (1 - t) = 2 := by
  refine ⟨1 / 2, by norm_num [mem_Ioo], by norm_num, ?_⟩
  rw [realTwoLevel_gap]
  have hRadicand : ((1 : ℝ) / 2 - (1 - 1 / 2)) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 := by norm_num
  rw [hRadicand, Real.sqrt_sq (by norm_num)]

end CoelestisTest.Organic
