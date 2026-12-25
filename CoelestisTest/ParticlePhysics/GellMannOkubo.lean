import Coelestis.ParticlePhysics.GellMannOkubo
import Mathlib.Tactic.NormNum

/-! # PP-04 tests

With `a = 100`, `b = -8`, and `c = 2`, all four mass hypotheses in each theorem are
satisfied by the displayed model masses. The octet relation has both sides equal to
`404` and the decuplet spacing is `5`.
-/

namespace Coelestis.ParticlePhysics.Test

example : (2 : ℝ) * (93 + 109) = 3 * 100 + 104 := by
  apply gellMannOkubo_octet 100 (-8) 2 <;> norm_num [gellMannOkuboMass]

example :
    (104 : ℝ) - 99 = 5 ∧ (109 : ℝ) - 104 = 5 ∧ (114 : ℝ) - 109 = 5 := by
  have hMass := gellMannOkubo_decuplet 100 (-8) 2 99 104 109 114
    (by norm_num [gellMannOkuboMass]) (by norm_num [gellMannOkuboMass])
    (by norm_num [gellMannOkuboMass]) (by norm_num [gellMannOkuboMass])
  convert hMass using 2 <;> norm_num

end Coelestis.ParticlePhysics.Test

/-! # PP-04 tests for the spurion derivation of the Gell-Mann–Okubo formula

Known answers: the octet states are traceless (they lie in the adjoint), and with
`α = 1, β = 2, γ = 3` the `Λ` mass is `1 + 2·5/3 = 13/3`. Non-vacuity: with `β ≠ γ` the
nucleon and `Ξ` masses differ, so the breaking is not trivial, while the GMO relation still
holds; the decuplet spacing at `β = 3/10` is `1/10`.
-/

namespace Coelestis.ParticlePhysics.Test

open Coelestis.ParticlePhysics Matrix

example : trace octetLambda = 0 := by
  norm_num [octetLambda, Matrix.trace, Fin.sum_univ_three]

example : trace octetSigmaZero = 0 := by
  norm_num [octetSigmaZero, Matrix.trace, Fin.sum_univ_three]

example : octetSpurionMass 1 2 3 octetLambda = 13 / 3 := by
  rw [(octet_spurion_masses 1 2 3).2.2.2.1]; norm_num

example : octetSpurionMass 1 2 3 octetProton ≠ octetSpurionMass 1 2 3 octetXiZero := by
  rw [(octet_spurion_masses 1 2 3).1, (octet_spurion_masses 1 2 3).2.2.2.2]; norm_num

example : 2 * (octetSpurionMass 1 2 3 octetProton + octetSpurionMass 1 2 3 octetXiZero) =
    3 * octetSpurionMass 1 2 3 octetLambda + octetSpurionMass 1 2 3 octetSigmaPlus :=
  gellMannOkubo_octet_of_spurion 1 2 3

example : decupletSpurionMass 1 (3 / 10) decupletOmega -
    decupletSpurionMass 1 (3 / 10) decupletXiStar = 1 / 10 := by
  rw [(gellMannOkubo_decuplet_of_spurion 1 (3 / 10)).2.2]; norm_num

end Coelestis.ParticlePhysics.Test
