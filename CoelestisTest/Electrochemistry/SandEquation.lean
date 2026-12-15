import Coelestis.Electrochemistry.SandEquation

/-!
# Tests for EC-18 · Sand equation

1. **The hypotheses can hold together**: `D = 1`, `t = 1`, `n = F = i = c* = 1` (and `x = 1`)
   satisfy every hypothesis, and every theorem applies there.
2. **Known answer**: with `n = F = i = c* = 1` and `D = 1/π` Sand's transition time is
   `τ = π D (n F c*)² / (4 i²) = 1/4`, and the surface formula gives `c(1/4, 0) = 1 − 2·(1/2)/1 = 0`
   directly.
3. **Known answer (scaling)**: doubling the current quarters the transition time,
   `τ(2i) = τ(i)/4`.
-/

namespace Coelestis.Electrochemistry.Test

open Real Filter Topology Coelestis.DefectsDiffusion

/-- Test 1: every theorem applies at `D = 1`, `t = 1`, `n = F = i = c* = 1`. -/
example (x : ℝ) : ContDiff ℝ 2 (sandProfile 1 (1 / (1 * 1)) 1 1) ∧
    HasDerivAt (fun s => sandProfile 1 (1 / (1 * 1)) 1 s x)
      (1 * deriv (deriv (sandProfile 1 (1 / (1 * 1)) 1 1)) x) 1 :=
  sand_diffusion_equation one_pos one_pos x

example : 1 * deriv (sandProfile 1 (1 / (1 * 1)) 1 1) 0 = 1 / (1 * 1) ∧
    -(1 * 1) * intrinsicFlux (fun _ => 1) (sandProfile 1 (1 / (1 * 1)) 1 1) 0 = 1 :=
  sand_flux_boundary one_pos one_pos (by norm_num)

example : Tendsto (sandProfile 1 1 1 1) atTop (𝓝 1) ∧
    Tendsto (fun t => sandProfile 1 1 1 t 1) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => sandProfile 1 1 1 t 0) (𝓝[>] 0) (𝓝 1) :=
  ⟨sand_tendsto_bulk one_pos one_pos, sand_tendsto_initial one_pos zero_le_one,
    sand_tendsto_initial one_pos le_rfl⟩

example : (sandProfile 1 (1 / (1 * 1)) 1 1 0 = 0 ↔ 1 * √1 = 1 * 1 * 1 * √(π * 1) / 2) :=
  sand_equation one_pos (by norm_num) 1

example : 0 < sandTransitionTime 1 1 1 1 1 :=
  (sand_transition_time one_pos (by norm_num) one_pos one_pos).1

/-- Test 2: with `n = F = i = c* = 1`, `D = 1/π` the transition time is `1/4`. -/
example : sandTransitionTime 1 1 1 1 (1 / π) = 1 / 4 := by
  have hπ : π ≠ 0 := pi_ne_zero
  simp only [sandTransitionTime]
  field_simp

/-- Test 2: the surface concentration vanishes at `t = 1/4` when `D = 1/π`, computed from the
surface formula alone. -/
example : sandProfile 1 (1 / (1 * 1)) (1 / π) (1 / 4) 0 = 0 := by
  rw [sand_surface 1 1 (by positivity)]
  have hπ : π ≠ 0 := pi_ne_zero
  have h1 : π * (1 / π) = 1 := by field_simp
  have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h4, Real.sqrt_one]
  norm_num

/-- Test 3: doubling the current quarters Sand's transition time. -/
example (n F i cStar D : ℝ) (hi : i ≠ 0) :
    sandTransitionTime n F (2 * i) cStar D = sandTransitionTime n F i cStar D / 4 := by
  simp only [sandTransitionTime]
  field_simp
  ring

end Coelestis.Electrochemistry.Test
