import Coelestis.ChemicalEngineering.GraetzModalLimit

/-! Known-answer examples for ChemicalEngineering/GraetzModalLimit. -/
set_option autoImplicit false
namespace Coelestis.ChemicalEngineering
open Filter
open scoped Topology

example : Tendsto (fun z : ℝ => ∑' j : ℕ, (1 / 2 : ℝ) ^ j *
    Real.exp (-(((j : ℝ) + 1) * z))) atTop (𝓝 0) :=
  graetz_tail_zero _ (fun j => (j : ℝ) + 1)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)) (fun _ => by positivity)

example : Tendsto (fun _ : ℝ => (2 : ℝ)) atTop (𝓝 2) := by
  have h := graetz_nusselt_limit 2 1 (fun _ => 0) (fun _ => 0) (fun _ => 1)
    one_ne_zero summable_zero summable_zero (fun _ => one_pos)
  have hTwo : (2 : ℝ) ^ 2 / 2 = 2 := by norm_num
  simpa only [zero_mul, tsum_zero, add_zero, mul_one, div_one, hTwo] using h

end Coelestis.ChemicalEngineering
