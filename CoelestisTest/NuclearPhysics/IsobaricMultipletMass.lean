import Coelestis.NuclearPhysics.IsobaricMultipletMass

/-! A nondegenerate isospin-`3/2` quartet in an unnormalized weight basis. -/

namespace Coelestis.NuclearPhysics

private def quartetState (i : ℕ) (j : Fin 4) : ℝ := if j.val = i then 1 else 0

private noncomputable def quartetRaise : Module.End ℝ (Fin 4 → ℝ) where
  toFun v := ![0, v 0, v 1, v 2]
  map_add' u v := by
    funext j
    fin_cases j <;> simp
  map_smul' c v := by
    funext j
    fin_cases j <;> simp

private noncomputable def quartetPerturbation : Module.End ℝ (Fin 4 → ℝ) where
  toFun v := ![0, 3 * v 1, 8 * v 2, 15 * v 3]
  map_add' u v := by
    funext j
    fin_cases j <;> simp [mul_add]
  map_smul' c v := by
    funext j
    fin_cases j <;> simp <;> ring

private noncomputable def quartetMass (i : ℕ) : ℝ := (i : ℝ)^2 + 2 * i + 1

private theorem quartetRank :
    ⁅quartetRaise, ⁅quartetRaise, ⁅quartetRaise, quartetPerturbation⁆⁆⁆ = 0 := by
  apply LinearMap.ext
  intro v
  funext j
  fin_cases j <;>
    norm_num [LieRing.of_associative_ring_bracket, quartetRaise, quartetPerturbation]; ring

/-- The quartet satisfies the ladder and perturbation hypotheses with three nonzero links. -/
example : ∃ a b c : ℝ, ∀ i : ℕ, i ≤ 3 →
    quartetMass i = a + b * ((i : ℝ) - 3 / 2) + c * ((i : ℝ) - 3 / 2)^2 := by
  refine isobaric_multiplet_mass_equation 3 quartetRaise quartetPerturbation
    quartetState (fun _ => 1) quartetMass 1 ?_ ?_ ?_ ?_ quartetRank
  · intro i hi h
    have hz := congrFun h ⟨i, by omega⟩
    norm_num [quartetState] at hz
  · intro i hi
    norm_num
  · intro i hi
    funext j
    interval_cases i <;> fin_cases j <;> norm_num [quartetRaise, quartetState]
  · intro i hi
    funext j
    interval_cases i <;> fin_cases j <;>
      norm_num [quartetPerturbation, quartetState, quartetMass]

/-- The known mass values are 1, 4, 9 and 16, giving these centered coefficients. -/
example (i : ℕ) :
    quartetMass i = 25 / 4 + 5 * ((i : ℝ) - 3 / 2) + ((i : ℝ) - 3 / 2)^2 := by
  unfold quartetMass
  ring

end Coelestis.NuclearPhysics
