import Coelestis.CondensedMatter.GLPlanarScalarReconstruction

open Coelestis.CondensedMatter

example : 0 < glCriticalPotential (1 / 2) :=
  gl_critical_potential_pos (by norm_num) (by norm_num)

example :
    HasDerivAt (fun y => glCriticalPotential
      ((1 / 2 : ℝ) - glCriticalPotential (1 / 2) * (1 / 2) / Real.sqrt 2 * y))
      ((1 - (1 / 2 : ℝ) ^ 2) / Real.sqrt 2) 0 := by
  let c := glCriticalPotential (1 / 2) * (1 / 2) / Real.sqrt 2
  let f := fun y : ℝ => (1 / 2 : ℝ) - c * y
  have hzero : f 0 = 1 / 2 := by simp [f]
  have hf : HasDerivAt f (-(glCriticalPotential (f 0) * f 0) / Real.sqrt 2) 0 := by
    simpa [hzero, c, f, neg_div, neg_mul] using (((hasDerivAt_id (0 : ℝ)).const_mul c).const_sub (1 / 2 : ℝ))
  simpa only [hzero] using gl_critical_scalar_reconstruction f 0
    (by rw [hzero]; norm_num) (by rw [hzero]; norm_num) hf
