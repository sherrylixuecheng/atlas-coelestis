import Coelestis.ClassicalDynamics.LJClusterForce

/-!
# MD-10 · Axial stationarity witness

Two particles at unit distance attain the exact well depth and are stationary under
axial translation. The rational virial of an edge at distance 0.865 exceeds the
budget of a shortest edge of the eight-particle minimizer. On an eight-particle collinear
chain with unit spacing, the projected-force bound and the two-endpoint counting bound
both apply; the squared distance from site 0 to site 2 is 4 and the projection is 2.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation

private noncomputable def unitDimer : Config 2 := ![![0, 0, 0], ![1, 0, 0]]

private theorem dimer_collisionFree : CollisionFree unitDimer := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [sqDist, Fin.sum_univ_three, unitDimer] at *

private theorem dimer_pairs : unorderedPairs 2 = {(0, 1)} := by
  decide

example : ljEnergy unitDimer = -1 := by
  rw [ljEnergy, dimer_pairs, Finset.sum_singleton]
  norm_num [ljPair, sqDist, Fin.sum_univ_three, unitDimer]

example :
    HasDerivAt (fun t => ljEnergy (translateParticle unitDimer 0
      (fun a => unitDimer 0 a - unitDimer 1 a) t)) 0 0 := by
  apply lj_axial_stationary_of_global_minimum unitDimer dimer_collisionFree _ 0 1
  intro Y _
  have hw : ljPair (sqDist unitDimer 0 1) = -1 := by
    norm_num [ljPair, sqDist, Fin.sum_univ_three, unitDimer]
  simpa only [ljEnergy, dimer_pairs, Finset.sum_singleton, hw] using
    (ljPair_ge_neg_one (sqDist Y 0 1))

example : (13 / 4 : ℝ) <
    (((173 / 200 : ℝ) ^ 2)⁻¹) ^ 6 - (((173 / 200 : ℝ) ^ 2)⁻¹) ^ 3 := by
  norm_num

/-- Eight particles on the `x` axis at unit spacing. -/
private noncomputable def chain8 : Config 8 :=
  ![![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![3, 0, 0],
    ![4, 0, 0], ![5, 0, 0], ![6, 0, 0], ![7, 0, 0]]

private theorem chain8_sqDist_01 : sqDist chain8 0 1 = 1 := by
  norm_num [sqDist, Fin.sum_univ_three, chain8]

/-- Known answer: the squared distance from site 0 to site 2 is 4. -/
private theorem chain8_sqDist_02 : sqDist chain8 0 2 = 4 := by
  norm_num [sqDist, Fin.sum_univ_three, chain8]

/-- Known answer: the projection of the bond `0 → 2` on the shortest bond `0 → 1` is 2. -/
example : coordDot (fun a => chain8 0 a - chain8 2 a) (fun a => chain8 0 a - chain8 1 a) = 2 := by
  norm_num [coordDot, Fin.sum_univ_three, chain8]

/-- Non-vacuity: the projected-force bound applies to a shortest edge of the chain. -/
example :
    (12 * (sqDist chain8 0 2)⁻¹ ^ 4 - 12 * (sqDist chain8 0 2)⁻¹ ^ 7) *
        coordDot (fun a => chain8 0 a - chain8 2 a) (fun a => chain8 0 a - chain8 1 a) ≤
      12 * |(sqDist chain8 0 2)⁻¹ ^ 6 - (sqDist chain8 0 2)⁻¹ ^ 3| :=
  projected_force_le_abs chain8 0 1 2
    (by rw [chain8_sqDist_01, chain8_sqDist_02]; norm_num)
    (by rw [chain8_sqDist_02]; norm_num)

/-- Non-vacuity: the two-endpoint counting bound with unit weights on the chain. -/
example :
    (∑ k ∈ (Finset.univ.erase (0 : Fin 8)).erase 1, (fun _ : ℝ => (1 : ℝ)) (sqDist chain8 0 k)) +
        (∑ k ∈ (Finset.univ.erase (1 : Fin 8)).erase 0,
          (fun _ : ℝ => (1 : ℝ)) (sqDist chain8 1 k)) ≤
      (∑ p ∈ unorderedPairs 8, (fun _ : ℝ => (1 : ℝ)) (sqDist chain8 p.1 p.2)) -
        (fun _ : ℝ => (1 : ℝ)) (sqDist chain8 0 1) :=
  two_endpoint_sum_le chain8 0 1 (by decide) (fun _ => 1) (fun _ => zero_le_one)

end Coelestis.ClassicalDynamics
