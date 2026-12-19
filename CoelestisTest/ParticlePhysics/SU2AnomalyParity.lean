import Coelestis.ParticlePhysics.SU2AnomalyParity

/-! # PP-37 · Known answers for the doublet and higher-isospin sign factors -/

namespace Coelestis.ParticlePhysics

open scoped BigOperators

example : su2QuadraticIndex 0 = 0 ∧ su2QuadraticIndex 1 = 1 ∧
    su2QuadraticIndex 3 = 10 ∧ su2QuadraticIndex 5 = 35 := by
  decide

-- One doublet flips the sign, while two doublets leave it invariant.
example : (∏ _i ∈ Finset.range 1, (-1 : ℤ) ^ su2QuadraticIndex 1) = -1 := by
  decide

example : (∏ _i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex 1) = 1 := by
  decide

-- In the ordinary anomaly, a spin-5/2 multiplet cancels the sign of a single doublet.
example : (∏ i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex (4 * i + 1)) = 1 := by
  decide

-- A spin-3/2 multiplet leaves the ordinary sign of a single doublet unchanged.
example : (∏ i ∈ Finset.range 2, (-1 : ℤ) ^ su2QuadraticIndex (2 * i + 1)) = -1 := by
  decide

end Coelestis.ParticlePhysics
