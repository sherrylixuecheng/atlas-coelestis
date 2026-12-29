import Coelestis.ParticlePhysics.SMHyperchargeBranches

open Coelestis.ParticlePhysics

example : (-3 : ℚ) = -3 * 1 ∧ (6 : ℚ) = 6 * 1 ∧
    (((1 : ℚ) = 0 ∧ (2 : ℚ) = -(-4)) ∨
      ((-4 : ℚ) = -4 * 1 ∧ (2 : ℚ) = 2 * 1) ∨
      ((-4 : ℚ) = 2 * 1 ∧ (2 : ℚ) = -4 * 1)) :=
  sm_hypercharge_local_anomaly_branches 1 (-4) 2 (-3) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## PP-33.2–PP-33.4 (PP-12 restore): the cancellation is not trivial -/

namespace Coelestis.ParticlePhysics.SU3CubicTest

open Coelestis.ParticlePhysics Matrix

/-- The hypercharge-like colour generator `diag(1, 1, −2)`. -/
private def X : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 1, -2]

/-- Known answer: the triplet coefficient is `2 tr X³ = 2(1 + 1 − 8) = −12 ≠ 0`. -/
example : cubicAnomaly X X X = -12 := by
  simp [cubicAnomaly, X, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_three]
  norm_num

/-- Known answer: `Q` contributes `−24`, each antitriplet `+12`. -/
example : cubicAnomaly (quarkDoubletColour X) (quarkDoubletColour X) (quarkDoubletColour X) =
      -24 ∧
    cubicAnomaly (antitripletColour X) (antitripletColour X) (antitripletColour X) = 12 := by
  rw [cubicAnomaly_quarkDoublet, cubicAnomaly_antitriplet]
  have h : cubicAnomaly X X X = -12 := by
    simp [cubicAnomaly, X, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_three]
    norm_num
  rw [h]; norm_num

example : smGenerationSU3CubicAnomaly X X X = 0 := sm_generation_su3_cubic_anomaly_cancels X X X

end Coelestis.ParticlePhysics.SU3CubicTest
