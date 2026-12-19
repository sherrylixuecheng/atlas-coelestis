import Coelestis.Astrophysics.FLRWDistanceDuality

namespace Coelestis.Astrophysics

-- Constant unit scale factor gives equal emission and arrival intervals.
example : (1 : ℝ) = 1 / 1 := by
  exact flrw_arrival_time_dilation (fun s => s) (fun s => s + 2)
    (t := 0) (χ := 2) zero_lt_one
    (by rw [inv_one]; exact hasDerivAt_id' _)
    (by rw [inv_one]; exact hasDerivAt_id' _)
    ((hasDerivAt_id' (0 : ℝ)).add_const 2) (fun _ => rfl)

-- At redshift one the normalized photon flux gives four times d_A.
example : (12 : ℝ) = (1 + 1) ^ 2 * 3 := by
  exact flrw_distance_duality_of_photon_transport
    (ae := 1) (ao := 2) (S := 3) (τ := 2) (rate := 3) (energy := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Astrophysics
