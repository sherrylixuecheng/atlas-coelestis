import Coelestis.Electrochemistry.Cottrell

/-!
# Tests for EC-16 · Cottrell equation

1. **The hypotheses can hold together**: `D = 1`, `t = 1` (and `x = 1` for the initial limit)
   satisfy every hypothesis, and every theorem applies there with `c* = 1`.
2. **Known answer**: with `n = 1`, `F = 1`, `A = 1`, `c* = 1`, `D = π`, `t = 1/π` the Cottrell
   current `n F A c* √D / √(π t)` is `√π`, and the surface gradient is `c*/√(π D t) = 1/√π`.
3. **Known answer (Cottrell plot)**: the current falls as `t^{-1/2}`: quadrupling the time halves
   it, `i(4t) = i(t)/2`.
-/

namespace Coelestis.Electrochemistry.Test

open Real Filter Topology Coelestis.DefectsDiffusion

/-- Test 1: every theorem applies at `c* = 1`, `D = 1`, `t = 1`, `x = 1`. -/
example (x : ℝ) : ContDiff ℝ 2 (cottrellProfile 1 1 1) ∧
    HasDerivAt (fun s => cottrellProfile 1 1 s x) (1 * deriv (deriv (cottrellProfile 1 1 1)) x) 1 :=
  cottrell_diffusion_equation one_pos one_pos x

example : cottrellProfile 1 1 1 0 = 0 := cottrell_surface 1 1 1

example : Tendsto (cottrellProfile 1 1 1) atTop (𝓝 1) ∧
    Tendsto (fun t => cottrellProfile 1 1 t 1) (𝓝[>] 0) (𝓝 1) :=
  ⟨cottrell_tendsto_bulk one_pos one_pos, cottrell_tendsto_initial one_pos one_pos⟩

example : HasDerivAt (cottrellProfile 1 1 1) (1 / √(π * 1 * 1)) 0 :=
  cottrell_surface_gradient one_pos one_pos

/-- Test 2: with `D = π`, `t = 1/π` the current is `√π`. -/
example : -(1 * 1 * 1) * intrinsicFlux (fun _ => π) (cottrellProfile 1 π (1 / π)) 0 = √π := by
  rw [cottrell_current 1 1 1 pi_pos (by positivity)]
  have hπ : π ≠ 0 := pi_ne_zero
  simp [hπ]

/-- Test 2: the surface gradient at `D = π`, `t = 1/π` is `1/√π`. -/
example : HasDerivAt (cottrellProfile 1 π (1 / π)) (1 / √π) 0 := by
  have h := cottrell_surface_gradient (cStar := 1) pi_pos (by positivity : (0 : ℝ) < 1 / π)
  have hπ : π ≠ 0 := pi_ne_zero
  have e : π * π * (1 / π) = π := by field_simp
  rwa [e] at h

/-- Test 3: quadrupling the time halves the Cottrell current. -/
example (n F A cStar D t : ℝ) (hD : 0 < D) (ht : 0 < t) :
    -(n * F * A) * intrinsicFlux (fun _ => D) (cottrellProfile cStar D (4 * t)) 0 =
      (-(n * F * A) * intrinsicFlux (fun _ => D) (cottrellProfile cStar D t) 0) / 2 := by
  rw [cottrell_current n F A hD (by positivity), cottrell_current n F A hD ht]
  have h4 : √(π * (4 * t)) = 2 * √(π * t) := by
    rw [show π * (4 * t) = 2 ^ 2 * (π * t) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hpt : 0 < √(π * t) := Real.sqrt_pos.mpr (by positivity)
  rw [h4]
  field_simp

end Coelestis.Electrochemistry.Test
