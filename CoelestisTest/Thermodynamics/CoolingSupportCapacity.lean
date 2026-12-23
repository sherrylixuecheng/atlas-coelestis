import Coelestis.Thermodynamics.CoolingSupportCapacity

open Set Filter Topology
namespace Coelestis.Thermodynamics

example : (1 : ℝ) - 0 ≤ ∑ _i : Unit, ∑ _j : Unit, (1 : ℝ) := by
  simpa using cooling_ground_capacity (Finset.univ : Finset Unit) (∅ : Finset Unit)
    (fun _ _ => 1) (by simp) (by simp)

/-- Three supported levels, one ground level `G = {0}`, uniform transfer `P j i = 1/3`:
the bound `3 - 1 ≤ ∑_{i ∈ S} ∑_{j ∉ G} P j i` holds. Known answer: it is attained, both
sides equal `2`. -/
example : ((Finset.univ : Finset (Fin 3)).card : ℝ) - ({0} : Finset (Fin 3)).card ≤
    ∑ i ∈ (Finset.univ : Finset (Fin 3)), ∑ j ∈ ({0} : Finset (Fin 3))ᶜ,
      (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) j i ∧
    ∑ _i ∈ (Finset.univ : Finset (Fin 3)), ∑ _j ∈ ({0} : Finset (Fin 3))ᶜ, (1 / 3 : ℝ) = 2 ∧
    ((Finset.univ : Finset (Fin 3)).card : ℝ) - ({0} : Finset (Fin 3)).card = 2 :=
  ⟨cooling_ground_capacity _ _ _ (by intro i _; norm_num) (by intro j _; norm_num),
    by norm_num [Finset.card_compl]⟩

/-- Population floor with populations `(1/2, 1/3, 1/6)` and floor `m = 1/6`. -/
example : (1 / 6 : ℝ) * (((Finset.univ : Finset (Fin 3)).card : ℝ) - ({0} : Finset (Fin 3)).card) ≤
    ∑ j ∈ ({0} : Finset (Fin 3))ᶜ, ∑ i : Fin 3,
      ![(1 / 2 : ℝ), 1 / 3, 1 / 6] i * (fun (_ _ : Fin 3) => (1 / 3 : ℝ)) j i :=
  cooling_support_population_floor _ _ _ _ (fun _ _ => by norm_num)
    (fun i => by fin_cases i <;> norm_num) (by intro i _; norm_num) (by intro j _; norm_num)
    (by norm_num) (fun i _ => by fin_cases i <;> norm_num)

end Coelestis.Thermodynamics
