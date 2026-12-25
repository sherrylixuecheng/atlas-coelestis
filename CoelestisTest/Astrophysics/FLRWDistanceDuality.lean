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

/-!
## Tests: time dilation and distance duality from the radial null ray

Static model: scale factor `a ≡ 1`, comoving distance `χ = 2`, arrival `s ↦ s + 2`. The null
condition holds, the time-dilation factor is `1`, and with `z = 0` the luminosity and angular
distances agree.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

theorem ac17StaticNull : ∀ s : ℝ, ∫ u in s..(s + 2), ((fun _ : ℝ => (1 : ℝ)) u)⁻¹ = 2 := by
  intro s
  simp

/-- Non-vacuity and known answer: in the static model the derived dilation factor is `1`. -/
example : (1 : ℝ) = (fun _ : ℝ => (1 : ℝ)) ((fun s : ℝ => s + 2) 0) / (fun _ : ℝ => (1 : ℝ)) 0 :=
  flrw_time_dilation_of_null_ray (a := fun _ => 1) (arrival := fun s => s + 2) (t := 0)
    continuous_const (fun _ => one_pos) ((hasDerivAt_id' (x := (0 : ℝ))).add_const 2) ac17StaticNull

/-- Known answer: the conformal time of the static model is `η(t) = t`. -/
example (t : ℝ) : flrwConformalTime (fun _ => 1) t = t := by
  simp [flrwConformalTime]

/-- Known answer: with `z = 0`, unit rate and energy and `S = 3`, the flux law forces
`d_L = d_A = 3`. -/
example : (3 : ℝ) = (1 + 0) ^ 2 * ((fun _ : ℝ => (1 : ℝ)) 0 * 3) :=
  flrw_distance_duality_of_null_ray (a := fun _ => 1) (arrival := fun s => s + 2) (t := 0)
    (τ := 1) (S := 3) (z := 0) (rate := 1) (energy := 1) (dL := 3)
    continuous_const (fun _ => one_pos) ((hasDerivAt_id' (x := (0 : ℝ))).add_const 2) ac17StaticNull
    (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Astrophysics
