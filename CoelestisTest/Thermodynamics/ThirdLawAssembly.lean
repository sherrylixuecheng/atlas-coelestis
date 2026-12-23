import Coelestis.Thermodynamics.ThirdLawAssembly

/-!
# Tests for TH-23 · Third law (assembly)

Model: a two-level target `σ = Bool` with energies `0` and `1` (`true` excited), a one-state
bath `ι = Unit` with energy `0`, `β = 1`, `εmax = 1`, `Emax = 0`.

1. **Witness.** The hypotheses of all three theorems hold together, with the identity as the
   joint unitary and, for the Nernst part, two one-level spectra of energy `0`.
2. **Known answers.** The partition function is `1 + e^{-1}`, the floor is
   `e^{-1}/(1 + e^{-1})`, and with the identity unitary the excited population equals the
   initial Gibbs value `e^{-1}/(1 + e^{-1})`, which attains the floor.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics.AssemblyTest

open Coelestis.Thermodynamics Filter Topology

/-- Target energies: `false ↦ 0`, `true ↦ 1`. -/
private noncomputable def εT : Bool → ℝ := fun b => if b then 1 else 0

/-- Bath energy `0` on one state. -/
private def EB : Unit → ℝ := fun _ => 0

private theorem partition_val : thirdLawPartition 1 εT EB = 1 + Real.exp (-1) := by
  simp [thirdLawPartition, thirdLawWeight, εT, EB, Fintype.sum_prod_type, add_comm]

/-- Test 2: known value of the floor. -/
private theorem floor_val :
    thirdLawFloor 1 εT EB 1 0 = Real.exp (-1) / (1 + Real.exp (-1)) := by
  rw [thirdLawFloor, partition_val]
  simp

/-- Test 2: with the identity unitary the excited population is the initial Gibbs value. -/
private theorem population_val :
    thirdLawTargetPopulation 1 εT EB 1 true = Real.exp (-1) / (1 + Real.exp (-1)) := by
  rw [thirdLawTargetPopulation, ← partition_val]
  simp [thirdLawGibbs, thirdLawWeight, εT, EB]
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]

/-- Test 1: the hypotheses of TH-23.1 hold together. -/
example : 0 < thirdLawFloor 1 εT EB 1 0 ∧
    thirdLawFloor 1 εT EB 1 0 ≤ thirdLawTargetPopulation 1 εT EB 1 true :=
  thirdLaw_population_floor εT EB one_pos (fun s => by cases s <;> norm_num [εT])
    (fun _ => le_refl _) 1 (one_mem _) true

/-- Test 1: the hypotheses of the combined statement TH-23.3 hold together. -/
example : Tendsto (fun β' => finiteGibbsEntropy (fun _ : Unit => (0 : ℝ)) β' -
    finiteGibbsEntropy (fun _ : Unit => (0 : ℝ)) β') atTop (𝓝 0) :=
  (thirdLaw_qualitative (σ := Bool) (ι := Unit) (fun _ : Unit => (0 : ℝ))
    (fun _ : Unit => (0 : ℝ)) (fun _ => le_refl _) (fun _ => le_refl _) ⟨(), rfl⟩ ⟨(), rfl⟩
    rfl (εmax := 1) (Emax := 0) εT EB one_pos (fun s => by cases s <;> norm_num [εT]) (fun _ => le_refl _)).1

end Coelestis.Thermodynamics.AssemblyTest
