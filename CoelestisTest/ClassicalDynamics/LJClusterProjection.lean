import Coelestis.ClassicalDynamics.LJClusterProjection

/-!
# MD-25 · Projected-force separation checks

A collinear configuration realizes the full attraction projection factor at an axis
of length 0.88 and a unit incident distance. The Cs trial configuration witnesses
collision freedom and the energy sublevel used in the estimate.

Partial witness: the only hypothesis of `lj8_global_minimizer_separation_projection`,
global minimality, stays abstract, because no LJ8 global minimizer is constructed in
Lean (its existence and identity are the open MD-10 conjecture). The theorem is instead
applied to a concrete configuration with a pair at distance 1/2, which it rules out
as a global minimizer.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation

private noncomputable def lineConfiguration : Config 8 := fun i a =>
  if a = 0 then (if i = 1 then -(22 / 25 : ℝ) else if i = 2 then 1 else i.val) else 0

example : sqDist lineConfiguration 0 1 = (22 / 25 : ℝ) ^ 2 ∧
    sqDist lineConfiguration 0 2 = 1 ∧ sqDist lineConfiguration 0 1 ≤ sqDist lineConfiguration 0 2 := by
  norm_num [lineConfiguration, sqDist, Fin.sum_univ_three] <;> decide

example : |coordDot (fun a => lineConfiguration 0 a - lineConfiguration 2 a)
      (fun a => lineConfiguration 0 a - lineConfiguration 1 a) / sqDist lineConfiguration 0 2| =
    (22 / 25 : ℝ) := by
  norm_num [lineConfiguration, coordDot, sqDist, Fin.sum_univ_three] <;> decide

example : ∃ X : Config 8, CollisionFree X ∧ ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper := by
  obtain ⟨hfree, hE⟩ := lj8_Cs_witness_upper_bound
  exact ⟨csConfig, hfree, hE.le⟩

/-- A collinear chain with spacing 1/2 along the first axis. -/
private noncomputable def shortConfiguration : Config 8 := fun i a =>
  if a = 0 then (i.val : ℝ) / 2 else 0

/-- Known answer: the first pair of the chain is at squared distance 1/4. -/
private lemma shortConfiguration_sqDist : sqDist shortConfiguration 0 1 = 1 / 4 := by
  norm_num [shortConfiguration, sqDist, Fin.sum_univ_three] <;> decide

/-- Concrete application: a configuration with a pair closer than 0.872 is not a global
minimizer, since `1/4 < (109/125)^2` contradicts the separation bound. -/
example : ¬ LJ8RigidityUniqueness.globalMinimizer shortConfiguration := by
  intro hmin
  have hSep :=
    lj8_global_minimizer_separation_projection shortConfiguration hmin 0 1 (by decide)
  rw [shortConfiguration_sqDist] at hSep
  norm_num at hSep

/-- The theorem combined with the Cs trial energy: a global minimizer is separated and
lies in the energy sublevel `ljEnergy ≤ energyUpper`. -/
example (X : Config 8) (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    (109 / 125 : ℝ) ^ 2 < sqDist X 0 1 ∧ ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper := by
  obtain ⟨hfree, hE⟩ := lj8_Cs_witness_upper_bound
  exact ⟨lj8_global_minimizer_separation_projection X hmin 0 1 (by decide),
    (hmin.2 csConfig hfree).trans hE.le⟩

end Coelestis.ClassicalDynamics
