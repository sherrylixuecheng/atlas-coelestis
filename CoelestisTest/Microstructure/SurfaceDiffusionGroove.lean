import Coelestis.Microstructure.SurfaceDiffusionGroove

/-! Tests for MK-26 (Mullins similarity reduction and scaling for surface-diffusion grooves).

Gap: no nonzero groove solution is constructed, and the uniqueness hypothesis `hu` of
`groove_scaling` is kept abstract in both of its applications below. -/

namespace Coelestis.Microstructure.Test

/-- Known answer: `λ(t) = (B t)^(1/4)` at `B = t = 1`. -/
example : grooveScale 1 1 = 1 := by norm_num [grooveScale]

/-- Known answer: `λ = (4 · 4)^(1/4) = 2`. -/
example : grooveScale 4 4 = 2 := by
  rw [grooveScale, show (4 : ℝ) * 4 = (2 : ℝ) ^ ((4 : ℕ) : ℝ) by
      rw [Real.rpow_natCast]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The similarity theorem at the concrete point `B = 1`, `t = 1`, `x = 3` with the linear
wedge profile `F = id`, which solves the reduced ODE: the ansatz solves the PDE there. -/
example :
    deriv (fun s => grooveScale 1 s * (3 / grooveScale 1 s)) 1 =
      - (1 : ℝ) * iteratedDeriv 4 (fun y => grooveScale 1 1 * (y / grooveScale 1 1)) 3 := by
  apply (surface_diffusion_groove_similarity id 1 1 3 one_pos one_pos contDiff_id).mpr
  simp [iteratedDeriv_id]

-- A linear wedge preserves its slope and is stationary under surface diffusion.
example (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => grooveScale 1 s * (x / grooveScale 1 s)) t =
      - (1 : ℝ) * iteratedDeriv 4 (fun y => grooveScale 1 t * (y / grooveScale 1 t)) x := by
  apply (surface_diffusion_groove_similarity id 1 t x one_pos ht contDiff_id).mpr
  simp [iteratedDeriv_id]

-- A flat surface meets every clause for zero slope.
private theorem flat_solution : GrooveSolution 1 0 (fun _ _ => 0) := by
  refine ⟨fun _ _ => contDiff_const, fun _ _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds, fun _ _ => ?_, fun t _ _ _ => ?_⟩
  · simp [iteratedDeriv_const]
  · simpa [iteratedDeriv_const] using hasDerivAt_const t (0 : ℝ)

/-- `groove_scaling` on the flat zero-slope solution (`c = 2`, `t = 1`, `x = 3`);
`GrooveSolution` is discharged, uniqueness stays abstract. -/
example (hu : ∀ g, GrooveSolution 1 0 g → ∀ t > 0, ∀ x ≥ 0, g t x = 0) :=
  groove_scaling 1 0 (fun _ _ => 0) flat_solution hu 2 1 3 (by norm_num) one_pos (by norm_num)

-- A sixteenfold time dilation doubles the lengths.
example (h : ℝ → ℝ → ℝ) (hh : GrooveSolution 1 1 h)
    (hu : ∀ g, GrooveSolution 1 1 g → ∀ t > 0, ∀ x ≥ 0, g t x = h t x) :
    h 16 0 = 2 * h 1 0 := by
  simpa [show (2 : ℝ)^4 = 16 by norm_num] using groove_scaling 1 1 h hh hu 2 1 0 (by norm_num) one_pos le_rfl

end Coelestis.Microstructure.Test
