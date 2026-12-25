import Coelestis.Thermodynamics.CoolingResourceAssembly

/-! Tests for the TH-35 resource-law assembly `cooling_resource_time_floor`.

Non-degenerate instance: a qubit (gap `Δ = 1`) at `β = 1` coupled to a two-level bath with
energies `E = (0, 2)`. The joint map swaps `|excited, 0⟩ ↔ |ground, 1⟩`, a doubly stochastic
permutation. The excited population becomes `e^{-2}/(1 + e^{-2})` (known answer), so the qubit
ends at `T = 1/2`. With bandwidth `hi - lo = 2` reachable at `rate = 1` by `t = 2`, the
assembly gives `(Δ/T - βΔ)/(β · rate) = 1 ≤ 2`. -/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

private def crE : Fin 2 → ℝ := ![0, 2]

private def crσ : Equiv.Perm (Bool × Fin 2) := Equiv.swap (true, 0) (false, 1)

private noncomputable def crP : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ :=
  fun y x => if x = crσ y then 1 else 0

private lemma crP_cooling : IsCoolingTransition crP := by
  refine ⟨?_, ?_, ?_⟩
  · intro y x
    simp only [crP]
    split <;> norm_num
  · intro y
    simp [crP]
  · intro x
    have h (y : Bool × Fin 2) : (x = crσ y) ↔ (y = crσ x) := by
      rw [eq_comm, crσ, Equiv.swap_apply_eq_iff]
    simp only [crP, h]
    simp

/-- Known answer: the swap leaves the qubit excited with the Gibbs weight at `T = 1/2`. -/
private lemma crPopulation :
    coolingExcitedPopulation 1 1 crE crP =
      Real.exp (-1 / (1 / 2)) / (1 + Real.exp (-1 / (1 / 2))) := by
  have h3 : Real.exp (-3) = Real.exp (-1) * Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  simp [coolingExcitedPopulation, coolingPartition, coolingGibbsWeight, crP, crσ, crE,
    Fintype.sum_prod_type, Fin.sum_univ_two, Equiv.swap_apply_def]
  norm_num [h3]
  field_simp
  ring

/-- Witness: all hypotheses of the assembly hold together, and the time floor evaluates to 1. -/
example : ((1 : ℝ) / (1 / 2) - 1 * 1) / (1 * 1) ≤ 2 :=
  cooling_resource_time_floor (β := 1) (Δ := 1) (lo := 0) (hi := 2) (T := 1 / 2) (rate := 1)
    (t := 2) crE crP one_pos one_pos
    (by intro b; fin_cases b <;> norm_num [crE]) crP_cooling (by norm_num) crPopulation
    one_pos (by norm_num)

end Coelestis.Thermodynamics
