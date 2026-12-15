import Coelestis.StatMech.KirkwoodBuff

/-!
# Tests for SM-17 · Kirkwood–Buff number fluctuations

The ensemble has two equiprobable configurations. Both species are absent from both
sites in the first configuration. In the second each species has two particles at
each site. Each mean occupancy is one and each total count takes values zero and four.
-/

namespace Coelestis.StatMech.Test

private noncomputable def kbUniformTwo : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fin.sum_univ_two, ← two_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp))

private def kbOccupancy (ω : Fin 2) (_ _ : Fin 2) : ℕ :=
  if ω = 0 then 0 else 2

/-- Both density hypotheses hold for either species and site. -/
private theorem kbOccupancy_mean (i x : Fin 2) :
    kbExpectation kbUniformTwo (fun ω => (kbOccupancy ω i x : ℝ)) = 1 := by
  norm_num [kbExpectation, kbUniformTwo, kbOccupancy, Fin.sum_univ_two,
    ENNReal.toReal_inv]

/-- On one site, two particles of one species give two ordered distinct pairs. -/
example : kbPairDistribution kbUniformTwo kbOccupancy 0 0 0 0 1 1 = 1 := by
  norm_num [kbPairDistribution, kbExpectation, kbUniformTwo, kbOccupancy, Fin.sum_univ_two,
    ENNReal.toReal_inv]

/-- Distinct species on one site contribute four ordered pairs in the occupied state. -/
example : kbPairDistribution kbUniformTwo kbOccupancy 0 1 0 0 1 1 = 2 := by
  norm_num [kbPairDistribution, kbExpectation, kbUniformTwo, kbOccupancy, Fin.sum_univ_two,
    ENNReal.toReal_inv]

/-- For equal species, the pair sum contributes two and the mean count contributes two. -/
example : (if (0 : Fin 2) = 0 then kbExpectation kbUniformTwo (kbParticleCount kbOccupancy 0)
      else 0) + 1 * 1 * ∑ x, ∑ y, (kbPairDistribution kbUniformTwo kbOccupancy 0 0 x y 1 1 - 1)
      = 4 := by
  rw [← kirkwoodBuff_number_covariance kbUniformTwo kbOccupancy 0 0 1 1
    zero_lt_one zero_lt_one (kbOccupancy_mean 0) (kbOccupancy_mean 0)]
  norm_num [kbParticleCount, kbExpectation, kbUniformTwo, kbOccupancy, Fin.sum_univ_two,
    ENNReal.toReal_inv]

/-- For distinct species, the pair sum accounts for the full covariance of four. -/
example : 1 * 1 * ∑ x, ∑ y, (kbPairDistribution kbUniformTwo kbOccupancy 0 1 x y 1 1 - 1)
    = 4 := by
  have h := kirkwoodBuff_number_covariance kbUniformTwo kbOccupancy 0 1 1 1
    zero_lt_one zero_lt_one (kbOccupancy_mean 0) (kbOccupancy_mean 1)
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, zero_add] at h
  rw [← h]
  norm_num [kbParticleCount, kbExpectation, kbUniformTwo, kbOccupancy, Fin.sum_univ_two,
    ENNReal.toReal_inv]

end Coelestis.StatMech.Test
