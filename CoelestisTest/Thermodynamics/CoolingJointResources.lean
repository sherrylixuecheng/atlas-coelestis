import Coelestis.Thermodynamics.CoolingJointResources

/-!
# Checks of the joint cooling-resource bounds (TH-36)

Non-vacuity: a qubit with gap `Δ = 1` at `β = 1`, a one-state bath carrying no
energy terms (`N = 0`, `J = 0`) and the identity transition (no work, `W = 0`)
satisfy every hypothesis; the excited population is then the Gibbs value at
`T = 1/β = 1`, so `hg` holds. The resource bound reads
`1 ≤ min 1 (log (1 + e))`: the bath-range bound is saturated.
Known answers: `coolingJointEnergy` adds the gap to the bath energy, and the idle
transition leaves the excited population `e⁻¹ / (1 + e⁻¹)`.
-/

set_option autoImplicit false

open Coelestis.Thermodynamics

private theorem one_isCoolingTransition :
    IsCoolingTransition (1 : Matrix (Bool × Unit) (Bool × Unit) ℝ) := by
  refine ⟨?_, fun _ => by simp [Matrix.one_apply], fun _ => by simp [Matrix.one_apply]⟩
  intro y x
  simp only [Matrix.one_apply]
  split <;> norm_num

private theorem one_no_work (Δ : ℝ) (E : Unit → ℝ) :
    ∀ y x, (1 : Matrix (Bool × Unit) (Bool × Unit) ℝ) y x ≠ 0 →
      coolingJointEnergy Δ E x - coolingJointEnergy Δ E y ≤ 0 := by
  intro y x h
  by_cases he : y = x
  · simp [he]
  · simp [Matrix.one_apply, he] at h

/-- Known answer: the idle transition keeps the Gibbs excited population at `β = Δ = 1`. -/
private theorem idle_population :
    coolingExcitedPopulation 1 1 (fun i : Unit => ∑ j : Fin 0, (Fin.elim0 j : Unit → ℝ) i)
      (1 : Matrix (Bool × Unit) (Bool × Unit) ℝ) =
      Real.exp (-1 / 1) / (1 + Real.exp (-1 / 1)) := by
  simp [coolingExcitedPopulation, coolingPartition, coolingGibbsWeight, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

/-- The joint resource bound applied to the idle qubit: `1 ≤ min 1 (log (1 + e))`. -/
example : (1 : ℝ) / 1 ≤ min (1 * (1 + ((0 : ℕ) : ℝ) * 0))
    (1 * 0 + Real.log (1 + Real.exp (1 * 1))) :=
  cooling_joint_resource_bound (N := 0) 1 1 0 0 1 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    1 one_pos one_pos one_pos (fun j => Fin.elim0 j) one_isCoolingTransition
    (one_no_work 1 _) idle_population

/-- Work-population bound at `β = Δ = 1`, `W = 0` on a two-state bath. -/
example (E : Fin 2 → ℝ) :
    1 / (1 + Real.exp (1 * 1)) ≤ coolingExcitedPopulation 1 1 E 1 := by
  have hp : IsCoolingTransition (1 : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ) := by
    refine ⟨?_, fun _ => by simp [Matrix.one_apply], fun _ => by simp [Matrix.one_apply]⟩
    intro y x
    simp only [Matrix.one_apply]
    split <;> norm_num
  simpa using cooling_work_population 1 1 0 E 1 one_pos hp (by
    intro y x h
    by_cases he : y = x
    · simp [he]
    · simp [Matrix.one_apply, he] at h)

example : coolingJointEnergy 2 (fun i : Fin 2 => (i.val : ℝ)) (true, 1) = 3 := by
  norm_num [coolingJointEnergy]
