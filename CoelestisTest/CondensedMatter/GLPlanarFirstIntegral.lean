import Coelestis.CondensedMatter.GLPlanarFirstIntegral

/-! CD-20 checks. The module has no definitions of its own, and the critical
first-order equations have no elementary nonconstant solution, so the witness
is the uniform superconducting state `f = 1`, `A = 0`. It satisfies every
hypothesis (positivity, both first-order equations, both endpoint limits,
`A ≥ 0`), and the theorems return the known values: first integral `−1`
and zero slope on the superconducting branch. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CondensedMatter.GLPlanarFirstIntegralTest

theorem uniform_pos : ∀ x : ℝ, 0 < (fun _ : ℝ => (1 : ℝ)) x := fun _ => by norm_num

theorem uniform_hf : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1 : ℝ))
    (-((fun _ : ℝ => (0 : ℝ)) x * (fun _ : ℝ => (1 : ℝ)) x) / Real.sqrt 2) x := by
  intro x
  convert hasDerivAt_const x (1 : ℝ) using 1
  simp

theorem uniform_hA : ∀ x : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ))
    ((1 - (fun _ : ℝ => (1 : ℝ)) x ^ 2) / Real.sqrt 2) x := by
  intro x
  convert hasDerivAt_const x (0 : ℝ) using 1
  simp

/-- Known answer: the first integral equals `−1` at the superconducting endpoint. -/
example : (0 : ℝ) ^ 2 - 1 ^ 2 + 2 * Real.log 1 = -1 :=
  gl_planar_first_integral_at_superconducting_endpoint (fun _ => 1) (fun _ => 0)
    uniform_pos uniform_hf uniform_hA tendsto_const_nhds tendsto_const_nhds 0

/-- Witness for the branch theorem (all hypotheses including `0 ≤ A x`). -/
example : HasDerivAt (fun _ : ℝ => (1 : ℝ))
    (-(1 * Real.sqrt (1 ^ 2 - 1 - 2 * Real.log 1)) / Real.sqrt 2) 0 :=
  gl_planar_critical_superconducting_branch (fun _ => 1) (fun _ => 0)
    uniform_pos uniform_hf uniform_hA tendsto_const_nhds tendsto_const_nhds 0 le_rfl

end Coelestis.CondensedMatter.GLPlanarFirstIntegralTest
