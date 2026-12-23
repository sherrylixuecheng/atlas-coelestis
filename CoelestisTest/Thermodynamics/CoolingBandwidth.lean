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

/-! Non-degenerate instance: a qubit (gap `Δ = 1`) at `β = 1` coupled to a two-level bath
with energies `E = (0, 2)`. The joint map swaps `|excited, 0⟩ ↔ |ground, 1⟩` (a doubly
stochastic permutation). The excited population becomes `e^{-2}/(1 + e^{-2})`, i.e. the
qubit is cooled to `T = 1/2`. With bandwidth `hi - lo = 2` reachable at `rate = 1` by
`t = 2`, the theorem gives `(Δ/T - βΔ)/(β · rate) ≤ t`, here `(2 - 1)/1 ≤ 2`. -/

private def cbE : Fin 2 → ℝ := ![0, 2]

private def cbσ : Equiv.Perm (Bool × Fin 2) := Equiv.swap (true, 0) (false, 1)

private noncomputable def cbP : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ :=
  fun y x => if x = cbσ y then 1 else 0

private lemma cbP_cooling : IsCoolingTransition cbP := by
  refine ⟨?_, ?_, ?_⟩
  · intro y x
    simp only [cbP]
    split <;> norm_num
  · intro y
    simp [cbP]
  · intro x
    have h (y : Bool × Fin 2) : (x = cbσ y) ↔ (y = cbσ x) := by
      rw [eq_comm, cbσ, Equiv.swap_apply_eq_iff]
    simp only [cbP, h]
    simp

private lemma cbPopulation :
    coolingExcitedPopulation 1 1 cbE cbP =
      Real.exp (-1 / (1 / 2)) / (1 + Real.exp (-1 / (1 / 2))) := by
  have h3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  simp [coolingExcitedPopulation, coolingPartition, coolingGibbsWeight, cbP, cbσ, cbE,
    Fintype.sum_prod_type, Fin.sum_univ_two, Equiv.swap_apply_def]
  norm_num [h3]
  field_simp
  ring

example : ((1 : ℝ) / (1 / 2) - 1 * 1) / (1 * 1) ≤ 2 :=
  cooling_time_lower_bound (β := 1) (Δ := 1) (lo := 0) (hi := 2) (T := 1 / 2) (rate := 1)
    (t := 2) cbE cbP one_pos one_pos
    (by intro b; fin_cases b <;> norm_num [cbE]) cbP_cooling (by norm_num) cbPopulation
    one_pos (by norm_num)

end Coelestis.Thermodynamics
