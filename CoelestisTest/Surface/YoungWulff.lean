import Coelestis.Surface.YoungWulff

/-! Non-vacuity witnesses and known answers for the spherical cap and Wulff box (SF-09). -/

namespace Coelestis.Surface

/-- The unit hemisphere has volume `2π/3` and, for equal solid tensions and unit
liquid-vapor tension, excess energy `2π`. -/
example : capScaledVolume 1 0 = 2 ∧ capScaledEnergy 1 1 1 1 0 = 2 := by
  norm_num [capScaledVolume, capScaledEnergy]

/-- A cap path with the required first-order volume constraint and stationary energy
at the unit hemisphere. Young's equation gives the known right-angle balance. -/
example : (1 : ℝ) - 1 = 1 * 0 := by
  let radius : ℝ → ℝ := fun u => 1 + u * (1 / 2)
  have hc := hasDerivAt_id (0 : ℝ)
  have hr : HasDerivAt radius (1 / 2) 0 := by
    simpa [radius, id] using (hc.mul_const (1 / 2 : ℝ)).const_add 1
  have hv : HasDerivAt (fun u => capScaledVolume (radius u) u) 0 0 := by
    convert (hr.fun_pow 3).mul
      (((hasDerivAt_const 0 (2 : ℝ)).sub (hc.const_mul 3)).add (hc.fun_pow 3)) using 1
    · rfl
    · norm_num [radius, id, Pi.add_apply, Pi.sub_apply]
  have he : HasDerivAt (fun u => capScaledEnergy 1 1 1 (radius u) u) 0 0 := by
    simp only [capScaledEnergy, sub_self, zero_mul, add_zero]
    convert (hr.fun_pow 2).mul (((hasDerivAt_const 0 (1 : ℝ)).sub hc).const_mul (2 * 1)) using 1
    · rfl
    · norm_num [radius, id, Pi.add_apply, Pi.sub_apply]
  exact young_of_cap_stationary hr (by norm_num [radius])
    (by norm_num [Set.mem_Ioo]) hv he

/-- For paired tensions `(1,2,3)` and volume six, the Wulff box has energy eighteen,
while the box of sides `(2,1,3)` has strictly greater energy. -/
example : boxSurfaceEnergy 1 2 3 1 2 3 = 18 ∧ boxSurfaceEnergy 1 2 3 2 1 3 = 21 := by
  norm_num [boxSurfaceEnergy]

example : boxSurfaceEnergy 1 2 3 1 2 3 ≤ boxSurfaceEnergy 1 2 3 2 1 3 := by
  simpa using wulff_box_minimizes
    (gx := 1) (gy := 2) (gz := 3) (x := 2) (y := 1) (z := 3) (s := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Surface
