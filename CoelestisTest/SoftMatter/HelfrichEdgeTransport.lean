import Coelestis.SoftMatter.HelfrichEdgeTransport

open scoped InnerProductSpace
open Coelestis.SoftMatter

example (t : ℝ) : deriv (fun s : ℝ => -(1-s)) t = 1 := by
  rw [helfrich_reverse_tangent (fun s : ℝ => s) _ (fun _ => rfl) (differentiable_id) t]
  simp

example : (⟪deriv (fun s : ℝ => s) 0, (1 : ℝ)⟫_ℝ) = 1 := by
  apply helfrich_read_turn (N := (0 : ℝ))
  · simpa using hasDerivAt_id' (0 : ℝ)
  · simp
  · simp
