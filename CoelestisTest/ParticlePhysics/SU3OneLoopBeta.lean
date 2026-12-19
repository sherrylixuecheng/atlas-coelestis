import Coelestis.ParticlePhysics.SU3OneLoopBeta

open Coelestis.ParticlePhysics

section

example : su3OneLoopBeta 16 1 < 0 :=
  (su3_one_loop_beta_neg_iff 16 (by norm_num)).2 (by decide)

example : 0 < su3OneLoopBeta 17 1 := by
  unfold su3OneLoopBeta
  norm_num
  positivity

example : su3OneLoopBeta 0 1 = -11 / (16 * Real.pi ^ 2) := by
  norm_num [su3OneLoopBeta]

example (n_f : ℕ) : su3OneLoopBeta n_f 0 = 0 := by
  simp [su3OneLoopBeta]

end
