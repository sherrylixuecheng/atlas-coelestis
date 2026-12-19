import Coelestis.Microstructure.SurfaceDiffusionGroove

namespace Coelestis.Microstructure.Test

example : grooveScale 1 1 = 1 := by norm_num [grooveScale]

-- A linear wedge preserves its slope and is stationary under surface diffusion.
example (t x : ℝ) (ht : 0 < t) :
    deriv (fun s => grooveScale 1 s * (x / grooveScale 1 s)) t =
      - (1 : ℝ) * iteratedDeriv 4 (fun y => grooveScale 1 t * (y / grooveScale 1 t)) x := by
  apply (surface_diffusion_groove_similarity id 1 t x one_pos ht contDiff_id).mpr
  simp [iteratedDeriv_id]

-- A flat surface meets every clause for zero slope.
example : GrooveSolution 1 0 (fun _ _ => 0) := by
  refine ⟨fun _ _ => contDiff_const, fun _ _ => tendsto_const_nhds,
    fun _ _ => tendsto_const_nhds, fun _ _ => ?_, fun t _ _ _ => ?_⟩
  · simp [iteratedDeriv_const]
  · simpa [iteratedDeriv_const] using hasDerivAt_const t (0 : ℝ)

-- A sixteenfold time dilation doubles the lengths.
example (h : ℝ → ℝ → ℝ) (hh : GrooveSolution 1 1 h)
    (hu : ∀ g, GrooveSolution 1 1 g → ∀ t > 0, ∀ x ≥ 0, g t x = h t x) :
    h 16 0 = 2 * h 1 0 := by
  simpa [show (2 : ℝ)^4 = 16 by norm_num] using groove_scaling 1 1 h hh hu 2 1 0 (by norm_num) one_pos le_rfl

end Coelestis.Microstructure.Test
