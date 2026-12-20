import Coelestis.ChemicalEngineering.GraetzUniformGapTail

set_option autoImplicit false
open Filter
open scoped Topology
namespace Coelestis.ChemicalEngineering

/-- The zero-amplitude tail is a direct known-answer instance. -/
example : Tendsto (fun z : ℝ => ∑' j : ℕ, (0 : ℝ) *
    Real.exp (-(((j : ℝ) + 1) * z))) atTop (𝓝 0) := by
  apply graetz_tail_zero_of_uniform_gap (fun _ : ℕ => (0 : ℝ))
    (fun j : ℕ => (j : ℝ) + 1) 1
  · exact summable_zero
  · norm_num
  · intro j
    norm_num
    positivity

end Coelestis.ChemicalEngineering
