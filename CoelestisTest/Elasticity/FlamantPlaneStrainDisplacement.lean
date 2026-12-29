import Coelestis.Elasticity.FlamantPlaneStrainDisplacement

/-!
# EA-64 · Nonzero displacement and Hooke stress checks

For P = π, μ = 1 and ν = 0, the unit point on the inward normal
has compressive σ_yy = −2. The point at depth exp(1) has the explicit
normal displacement −1 in the chosen reference gauge.
-/

namespace Coelestis.Elasticity.FlamantPlaneStrainDisplacementTest

example : flamantHookeStress Real.pi 1 0 0 1 = (0, 0, -2) := by
  rw [flamant_displacement_hooke_stress Real.pi 1 0 0 1 one_pos (by norm_num) one_pos]
  simp [flamantSigmaXX, flamantSigmaXY, flamantSigmaYY, Real.pi_ne_zero]

example : flamantDisplacementY Real.pi 1 0 0 (Real.exp 1) = -1 := by
  simp only [flamantDisplacementY, mul_one, sub_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_add, zero_div, neg_one_mul, Real.log_pow, Real.log_exp]
  field_simp [Real.pi_ne_zero]
  <;> ring

end Coelestis.Elasticity.FlamantPlaneStrainDisplacementTest
