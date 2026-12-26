import Coelestis.ClassicalDynamics.PolyhedralWallVirialPressure

/-! MD-08 tests: two repelling particles held against the opposite end faces of a
`4 × 1 × 1` box. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ClassicalDynamics

open ClassicalMechanics Matrix Filter
open scoped Topology

private def boxSide (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def axisVector : Vec := ![1, 0, 0]

private def boxPair : ParticleSystem (Fin 2) where
  m := fun _ => 1
  x := fun _ i => (2 * boxSide i) • axisVector
  v := fun _ _ => 0
  a := fun _ _ => 0
  F := fun _ i j => if i = j then 0 else boxSide i • axisVector
  Fe := fun _ i => (-boxSide i) • axisVector
  hasDerivAt_x t _ := hasDerivAt_const t _
  hasDerivAt_v t _ := hasDerivAt_const t 0
  newton := by
    intro t i
    ext k
    fin_cases i <;> simp [Fin.sum_univ_two, boxSide]
  reaction := by
    intro t i j
    ext k
    fin_cases i <;> fin_cases j <;> simp [boxSide]

/-- Unit load of particle `i` on end face `i`; only the two end faces are loaded. -/
private def endLoad : ℝ → Fin 2 → Fin 2 → ℝ := fun _ i f => if i = f then 1 else 0

/-- Non-vacuity: the loaded box satisfies every hypothesis of the wall relation. -/
example : Tendsto (fun τ : ℝ => τ⁻¹ * ∫ t in (0 : ℝ)..τ,
    (2 * boxPair.kinetic t +
      (∑ i, ∑ j, (boxPair.x t i - boxPair.x t j) ⬝ᵥ boxPair.F t i j) / 2 -
        ∑ f : Fin 2, (2 : ℝ) * ∑ i, endLoad t i f)) atTop (𝓝 0) := by
  refine polyhedral_wall_virial boxPair (fun f => boxSide f • axisVector) (fun _ => 2) endLoad
    ?_ ?_ (fun _ => continuous_const) ⟨0, fun t => by simp [boxPair]⟩
  · intro t i
    ext k
    fin_cases i <;> simp [boxPair, endLoad, boxSide, Fin.sum_univ_two]
  · intro t i f hLoad
    fin_cases i <;> fin_cases f <;>
      simp_all [boxPair, endLoad, boxSide, axisVector, dotProduct, Fin.sum_univ_three]

/-- Known answer: the pair virial is `4`. -/
example (t : ℝ) :
    (∑ i, ∑ j, (boxPair.x t i - boxPair.x t j) ⬝ᵥ boxPair.F t i j) / 2 = 4 := by
  norm_num [boxPair, boxSide, axisVector, Fin.sum_univ_two, dotProduct, Fin.sum_univ_three]

/-- Known answer: with volume `4`, face areas `1, 1, 4, 4, 4, 4` and total load `2`, the
weighted pressure gives `3 V P = 4`; total load over total area gives `4/3`. -/
example : 3 * (4 : ℝ) * ((2 * 1 + 2 * 1) / (3 * 4)) = 4 ∧
    3 * (4 : ℝ) * ((1 + 1) / (1 + 1 + 4 + 4 + 4 + 4)) = 4 / 3 := by
  norm_num

end Coelestis.ClassicalDynamics
