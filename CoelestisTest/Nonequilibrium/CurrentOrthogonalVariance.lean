import Coelestis.Nonequilibrium.CurrentOrthogonalVariance

/-!
NE-16 · Zero increments and bounded-corrector limit checks, and a non-degenerate
witness in `ℓ²(ℕ)`: the unit coordinate vectors are pairwise orthogonal increments
of variance 1, so `n` steps have squared norm `n` and the corrected rate is 1.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter
open scoped Topology

example : Tendsto (fun n : ℕ => ‖(0 : ℝ) + 0‖ ^ 2 / (n : ℝ)) atTop (𝓝 (0 ^ 2)) := by
  apply current_variance_boundary_limit (fun _ => (0 : ℝ)) (fun _ => 0) 0 0
  · simp
  · simp [tendsto_const_nhds]


example : Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end Coelestis.Nonequilibrium

open Coelestis.Nonequilibrium
open scoped BigOperators

example (n : ℕ) : ‖∑ _j ∈ Finset.range n, (0 : ℝ)‖ ^ 2 = (n : ℝ) * 0 :=
  current_orthogonal_variance (fun _ => (0 : ℝ)) 0 (by simp) (by simp) n

open Filter
open scoped Topology

/-- Orthonormal increments: the `j`-th unit vector of `ℓ²(ℕ, ℝ)`. -/
private noncomputable def unitStep (j : ℕ) : lp (fun _ : ℕ => ℝ) 2 := lp.single 2 j (1 : ℝ)

private theorem unitStep_orth (i j : ℕ) (hij : i < j) :
    inner ℝ (unitStep i) (unitStep j) = 0 := by
  rw [unitStep, unitStep, lp.inner_single_left]
  simp [hij.ne]

private theorem unitStep_norm (j : ℕ) : ‖unitStep j‖ ^ 2 = 1 := by
  rw [unitStep, lp.norm_single (by norm_num)]
  simp

/-- Known answer through the theorem: three orthonormal steps have squared norm 3. -/
example : ‖∑ j ∈ Finset.range 3, unitStep j‖ ^ 2 = 3 := by
  rw [current_orthogonal_variance unitStep 1 unitStep_orth unitStep_norm 3]
  norm_num

/-- Witness: nonzero orthogonal increments with a zero corrector give rate `v = 1`. -/
example : Tendsto (fun n : ℕ => ‖(∑ j ∈ Finset.range n, unitStep j) + 0‖ ^ 2 / (n : ℝ))
    atTop (𝓝 1) :=
  current_corrected_orthogonal_variance_rate unitStep (fun _ => 0) 1 0 unitStep_orth
    unitStep_norm (fun _ => by simp)
