import Coelestis.Thermodynamics.CoolingJointResources

open Coelestis.Thermodynamics

example (β Δ : ℝ) (hβ : 0 < β) (E : Fin 2 → ℝ) :
    1 / (1 + Real.exp (β*Δ)) ≤ coolingExcitedPopulation β Δ E 1 := by
  have hp : IsCoolingTransition (1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ) := by
    refine ⟨?_,fun _ => by simp [Matrix.one_apply],fun _ => by simp [Matrix.one_apply]⟩
    intro y x
    simp only [Matrix.one_apply]
    split <;> norm_num
  simpa using cooling_work_population β Δ 0 E 1 hβ hp (by
    intro y x h
    by_cases he : y = x
    · simp [he]
    · simp [Matrix.one_apply,he] at h)

example : coolingJointEnergy 2 (fun i : Fin 2 => (i.val : ℝ)) (true,1) = 3 := by
  norm_num [coolingJointEnergy]
