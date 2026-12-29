import Coelestis.ParticlePhysics.GellMannOkubo
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.Basic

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

-- ==== appended: R-POOL-1 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! PP-04.5 tests. Non-vacuity: the product map `Φ X B = X B` is bilinear and
`SU(3)`-equivariant, so the theorem applies to it. Known answer: for this `Φ` and
`X = diag(x, x, z)` the proton mass is `x` and the `Ξ⁰` mass is `z`. -/

/-- The product map `(X, B) ↦ X B` is `SU(3)`-equivariant under conjugation. -/
theorem mul_su3_equivariant :
    ∀ U ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ, ∀ X B : Matrix (Fin 3) (Fin 3) ℂ,
      LinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ) (U * X * star U) (U * B * star U) =
        U * LinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ) X B * star U := by
  intro U hU X B
  have hu : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
  simp only [LinearMap.mul_apply', Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U) U, hu, Matrix.one_mul]

example (x z : ℂ) :
    let X : Matrix (Fin 3) (Fin 3) ℂ := !![x, 0, 0; 0, x, 0; 0, 0, z]
    let mass : Matrix (Fin 3) (Fin 3) ℂ → ℂ := fun B =>
      Matrix.trace (star B * LinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ) X B) /
        Matrix.trace (star B * B)
    2 * (mass !![0, 0, 1; 0, 0, 0; 0, 0, 0] + mass !![0, 0, 0; 0, 0, 0; 0, 1, 0]) =
      3 * mass !![1, 0, 0; 0, 1, 0; 0, 0, -2] + mass !![0, 1, 0; 0, 0, 0; 0, 0, 0] :=
  gellMannOkubo_octet_of_equivariant _ mul_su3_equivariant x z

example (x z : ℂ) :
    Matrix.trace (star (!![0, 0, 1; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) *
        LinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ) !![x, 0, 0; 0, x, 0; 0, 0, z]
          !![0, 0, 1; 0, 0, 0; 0, 0, 0]) = x ∧
    Matrix.trace (star (!![0, 0, 0; 0, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) *
        LinearMap.mul ℂ (Matrix (Fin 3) (Fin 3) ℂ) !![x, 0, 0; 0, x, 0; 0, 0, z]
          !![0, 0, 0; 0, 0, 0; 0, 1, 0]) = z := by
  constructor <;> simp [Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]

end Coelestis.ParticlePhysics.Test
