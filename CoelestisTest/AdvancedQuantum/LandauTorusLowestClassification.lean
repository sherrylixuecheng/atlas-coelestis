import Coelestis.AdvancedQuantum.LandauTorusLowestClassification

/-! QA-19 · Unit flux has exactly one mode. The explicit nonzero
unit-amplitude family is the Gaussian in each centered coordinate. -/

set_option autoImplicit false
namespace Coelestis.AdvancedQuantum

example : Module.finrank ℂ (landauTorusLowestModes 1 1 1 fun j => (j : ℝ)) = 1 := by
  apply landau_torus_lowest_dimension
  intro j
  push_cast <;> rfl

example :
    (fun (j : ℤ) x => landauLowestProfile 1 (j : ℝ) x) ∈
      landauTorusLowestModes 1 1 1 (fun j => (j : ℝ)) := by
  change (∀ (j : ℤ) x, landauLowestProfile 1 (j : ℝ) x =
    landauLowestProfile 1 (j : ℝ) x * landauLowestProfile 1 (j : ℝ) (j : ℝ)) ∧ _
  constructor
  · intro j x
    simp [landauLowestProfile]
  · intro j x
    simp only [landauLowestProfile, Int.cast_add, Nat.cast_one, Int.cast_one]
    rw [show x + 1 - ((j : ℝ) + 1) = x - (j : ℝ) by ring]

example : landauLowestProfile 1 0 0 = 1 := by simp [landauLowestProfile]

end Coelestis.AdvancedQuantum

open Coelestis.AdvancedQuantum

-- Four flux quanta on a torus of length 3 with centers 3j/4 and α = 2: four lowest modes.
example : Module.finrank ℂ
    (landauTorusLowestModes 2 3 4 fun j => 3 * (j : ℝ) / 4) = 4 := by
  apply landau_torus_lowest_dimension
  intro j
  push_cast
  ring

-- Off-center value of the α = 2 profile centered at 1: exp(-2·(3 - 1)²) = exp(-8).
example : landauLowestProfile 2 1 3 = (Real.exp (-8) : ℂ) := by
  simp only [landauLowestProfile]
  norm_num
