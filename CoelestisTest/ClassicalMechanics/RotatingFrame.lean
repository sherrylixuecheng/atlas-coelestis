import Coelestis.ClassicalMechanics.RotatingFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CM-29 · Tests for rotating frames

Uniform rotation about the `z` axis with unit angular speed, `R(t) = Rot_z(t)` and
`ω = (0, 0, 1)`, satisfies the frame hypotheses. A particle at rest at `(1, 0, 0)` in the
inertial frame, with no force, has rotating-frame position `r(t) = (cos t, −sin t, 0)`; it
satisfies all hypotheses of `newton_rotatingFrame_iff` and `jacobiIntegral_const_of_inertial`
together, and its Jacobi integral is `0`. Known answers: for `m = 1`, `ω = ẑ`, `v = r = x̂`,
the Coriolis force is `(0, −2, 0)`, the centrifugal force `(1, 0, 0)`, and with `ω̇ = ẑ` the
Euler force `(0, −1, 0)`.
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix Real

private noncomputable def rotZ (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos t, -sin t, 0; sin t, cos t, 0; 0, 0, 1]

private def ez : Fin 3 → ℝ := ![0, 0, 1]

private lemma rotZ_orth (t : ℝ) : (rotZ t)ᵀ * rotZ t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [sin_sq_add_cos_sq t]

private lemma rotZ_hasDerivAt (t : ℝ) :
    HasDerivAt rotZ (rotZ t * crossProductMatrix ez) t := by
  have h : HasDerivAt (fun s => (fun i j => rotZ s i j : Fin 3 → Fin 3 → ℝ))
      (fun i j => (rotZ t * crossProductMatrix ez) i j) t := by
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, ez, crossProductMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | exact hasDerivAt_const t _
        | exact hasDerivAt_cos t
        | exact hasDerivAt_sin t
        | exact (hasDerivAt_sin t).neg
  exact h

private noncomputable def pos (t : ℝ) : Fin 3 → ℝ := ![cos t, -sin t, 0]
private noncomputable def vel (t : ℝ) : Fin 3 → ℝ := ![-sin t, -cos t, 0]
private noncomputable def accel (t : ℝ) : Fin 3 → ℝ := ![-cos t, sin t, 0]

private lemma pos_hasDerivAt (t : ℝ) : HasDerivAt pos (vel t) t := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;> simp [pos, vel]
  · exact hasDerivAt_cos t
  · exact (hasDerivAt_sin t).neg
  · exact hasDerivAt_const t _

private lemma vel_hasDerivAt (t : ℝ) : HasDerivAt vel (accel t) t := by
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;> simp [vel, accel]
  · exact (hasDerivAt_sin t).neg
  · simpa using (hasDerivAt_cos t).fun_neg
  · exact hasDerivAt_const t _

/-- The inertial position of the particle is fixed at `(1, 0, 0)`. -/
private lemma inertial_pos (s : ℝ) : rotZ s *ᵥ pos s = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [rotZ, pos, mulVec, dotProduct, Fin.sum_univ_three] <;>
    nlinarith [sin_sq_add_cos_sq s]

private lemma inertial_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => rotZ s *ᵥ pos s) ((fun _ => (0 : Fin 3 → ℝ)) t) t := by
  simp only [inertial_pos]
  exact hasDerivAt_const t _

/-- Non-vacuity: all hypotheses of the inertial Jacobi theorem hold together. -/
example (t : ℝ) :
    jacobiIntegral 1 ez (fun _ => 0) (pos t) (vel t) =
      jacobiIntegral 1 ez (fun _ => 0) (pos 0) (vel 0) :=
  jacobiIntegral_const_of_inertial rotZ ez rotZ_orth rotZ_hasDerivAt 1 (fun _ => 0)
    (fun _ => 0) (fun _ => differentiableAt_const 0) (fun x y => by simp)
    pos vel accel pos_hasDerivAt vel_hasDerivAt (fun _ => 0) (fun _ => 0)
    inertial_hasDerivAt (fun s => hasDerivAt_const s 0) (fun s => by simp) t

/-- The rotating-frame equation of motion of the witness: fictitious forces alone. -/
example (t : ℝ) :
    (1 : ℝ) • accel t = 0 + coriolisForce 1 ez (vel t) + centrifugalForce 1 ez (pos t) +
      eulerForce 1 0 (pos t) :=
  (newton_rotatingFrame_iff rotZ (fun _ => ez) (fun _ => 0) rotZ_orth rotZ_hasDerivAt
    (fun s => hasDerivAt_const s ez) pos vel accel pos_hasDerivAt vel_hasDerivAt
    (fun _ => 0) (fun _ => 0) inertial_hasDerivAt (fun s => hasDerivAt_const s 0) 1
    (fun _ => 0) t).1 (by simp)

/-- Known answer: the Jacobi integral of the witness is `0`. -/
example : jacobiIntegral 1 ez (fun _ => 0) (pos 0) (vel 0) = 0 := by
  simp [jacobiIntegral, centrifugalPotential, ez, pos, vel, dotProduct, Fin.sum_univ_three,
    cross_apply]

example : coriolisForce 1 ez ![1, 0, 0] = ![0, -2, 0] := by
  funext i
  fin_cases i <;> simp [coriolisForce, ez, cross_apply]

example : centrifugalForce 1 ez ![1, 0, 0] = ![1, 0, 0] := by
  funext i
  fin_cases i <;> simp [centrifugalForce, ez, cross_apply]

example : eulerForce 1 ez ![1, 0, 0] = ![0, -1, 0] := by
  funext i
  fin_cases i <;> simp [eulerForce, ez, cross_apply]

end Coelestis.ClassicalMechanics.Test
