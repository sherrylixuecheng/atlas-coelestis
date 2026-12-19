import Coelestis.Thermodynamics.CoolingBandwidth

set_option autoImplicit false
namespace Coelestis.Thermodynamics

/-- Zero bath bandwidth and no change of state saturate the time bound at t = 0. -/
example : ((1 : ℝ) / 1 - 1 * 1) / (1 * 2) ≤ 0 := by
  let P : Matrix (Bool × Fin 1) (Bool × Fin 1) ℝ := 1
  have hP : IsCoolingTransition P := by
    refine ⟨?_, ?_, ?_⟩
    · intro y x
      simp only [P, Matrix.one_apply]
      split <;> norm_num
    · intro y
      simp [P, Matrix.one_apply]
    · intro x
      simp [P, Matrix.one_apply]
  exact cooling_time_lower_bound (β := 1) (Δ := 1) (lo := 0) (hi := 0)
    (T := 1) (rate := 2) (t := 0) (fun _ : Fin 1 => 0) P one_pos one_pos
    (by simp) hP one_pos (by
      norm_num [coolingExcitedPopulation, coolingPartition, coolingGibbsWeight,
        P, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_one, add_comm])
    (by norm_num) (by norm_num)

end Coelestis.Thermodynamics
