import Coelestis.Thermodynamics.KirchhoffDifferential

open Coelestis.Thermodynamics

example :
    HasDerivAt (fun t : ℝ => ∑ i : Bool, ((if i then (1 : ℤ) else -1) : ℝ) *
      ((if i then 5 else 2) * t)) 3 4 := by
  have h := kirchhoff_reaction_hasDerivAt (ι := Bool) (fun i => if i then 1 else -1)
    (fun i t => (if i then 5 else 2) * t) (fun i => if i then 5 else 2) 4
    (fun i => by simpa using (hasDerivAt_id (4 : ℝ)).const_mul (if i then 5 else 2))
  norm_num [Fintype.sum_bool] at h ⊢
  exact h
