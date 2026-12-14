import Coelestis.DefectsDiffusion.Darken

/-!
# Tests for DD-07 · Darken equations

1. **The hypotheses can hold together**: the linear profiles `c_A(x) = x`, `c_B(x) = 2 − x`
   (total `c = 2 ≠ 0`) satisfy `c_A + c_B = c`; with `D_A = 3`, `D_B = 1` the marker velocity is
   `(3 − 1) · 1/2 = 1`, and the theorems apply.
2. **Known answer, interdiffusion**: `D_A = 3`, `D_B = 1`, `x_A = 1/4`, `x_B = 3/4` give
   `D̃ = 3/4 · 3 + 1/4 · 1 = 5/2`.
3. **Dilute limits**: for `x_A = 0`, `D̃ = D_A` (a trace of `A` in `B` diffuses with its own
   intrinsic coefficient); for `x_A = 1`, `D̃ = D_B`.
4. **The frame condition is not automatic**: a stationary lattice (`v = 0`) does not give zero
   total flux when `D_A ≠ D_B` and the gradient is non-zero.
5. **Known answer, fluxes**: for the profiles of test 1 at `x = 1/2` (`x_A = 1/4`) the laboratory
   flux of `A` is `−5/2`.
6. **DD-07.4 applies**: the uniform couple `c_A = c_B = 1` with a resting lattice satisfies the
   frame condition and the continuity equation, so the lab-frame Fick law holds for it.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

lemma sum_linear : ∀ x : ℝ, (fun y : ℝ => y) x + (fun y : ℝ => 2 - y) x = 2 := by
  intro x; ring

/-- Test 1: the marker velocity of the linear profiles with `D_A = 3`, `D_B = 1` is `1`. -/
example (x : ℝ) : darkenMarkerVelocity (fun _ => 3) (fun _ => 1) (fun y => y) 2 x = 1 := by
  unfold darkenMarkerVelocity
  rw [deriv_moleFraction, deriv_id'']
  norm_num

/-- Test 1 (continued): with that velocity the total laboratory flux vanishes. -/
example (x : ℝ) :
    labFrameFlux (fun _ => 3) (fun y => y) (darkenMarkerVelocity (fun _ => 3) (fun _ => 1)
        (fun y => y) 2) x +
      labFrameFlux (fun _ => 1) (fun y => 2 - y) (darkenMarkerVelocity (fun _ => 3)
        (fun _ => 1) (fun y => y) 2) x = 0 :=
  (labFrameFlux_add_eq_zero_iff (by norm_num) sum_linear x).mpr rfl

/-- Test 2: `D̃ = 5/2` for `D_A = 3`, `D_B = 1`, `x_A = 1/4`. -/
example : darkenInterdiffusivity 3 1 (1 / 4) (3 / 4) = 5 / 2 := by
  norm_num [darkenInterdiffusivity]

/-- Test 3: dilute limits. -/
example (DA DB : ℝ) : darkenInterdiffusivity DA DB 0 1 = DA := by
  simp [darkenInterdiffusivity]

example (DA DB : ℝ) : darkenInterdiffusivity DA DB 1 0 = DB := by
  simp [darkenInterdiffusivity]

/-- Test 4: a stationary lattice does not satisfy the frame condition here. -/
example : labFrameFlux (fun _ => 3) (fun y => y) (fun _ => 0) 0 +
    labFrameFlux (fun _ => 1) (fun y => 2 - y) (fun _ => 0) 0 ≠ 0 := by
  rw [Ne, labFrameFlux_add_eq_zero_iff (by norm_num) sum_linear]
  unfold darkenMarkerVelocity
  rw [deriv_moleFraction, deriv_id'']
  norm_num

/-- Test 5: laboratory flux of `A` at `x = 1/2` equals `−5/2`. -/
example : labFrameFlux (fun _ => 3) (fun y => y)
    (darkenMarkerVelocity (fun _ => 3) (fun _ => 1) (fun y => y) 2) (1 / 2) = -(5 / 2) := by
  rw [labFrameFlux_A_eq_darken (by norm_num) sum_linear, deriv_id'']
  norm_num [darkenInterdiffusivity, moleFraction]

/-- Test 6: the hypotheses of DD-07.4 hold together for a uniform couple. -/
example : ∀ t x : ℝ, deriv (fun s => (fun (_ _ : ℝ) => (1 : ℝ)) s x) t =
      deriv (fun y => darkenInterdiffusivity 1 1 (moleFraction (fun _ => (1 : ℝ)) 2 y)
        (moleFraction (fun _ => (1 : ℝ)) 2 y) * deriv (fun _ => (1 : ℝ)) y) x := by
  have hflux : labFrameFlux (fun _ => (1 : ℝ)) (fun _ => 1) (fun _ => 0) = fun _ => 0 := by
    funext y; simp [labFrameFlux, intrinsicFlux]
  refine darken_fick_second_law (DA := fun _ _ => 1) (DB := fun _ _ => 1) (cB := fun _ _ => 1)
    (v := fun _ _ => 0) (by norm_num) (fun _ _ => by norm_num) (fun _ y => ?_) (fun _ _ => ?_)
  · simp [labFrameFlux, intrinsicFlux]
  · rw [hflux]; simpa using hasDerivAt_const _ (1 : ℝ)

end Coelestis.DefectsDiffusion.Test
