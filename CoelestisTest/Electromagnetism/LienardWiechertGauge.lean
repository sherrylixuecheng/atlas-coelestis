import Coelestis.Electromagnetism.LienardWiechertGauge

/-! EL-14.18 non-vacuity (a charge at half the light speed, observer off its line) and a static
known answer. -/

namespace CoelestisTest.Electromagnetism.LWGaugeTest

open Coelestis.Electromagnetism
open scoped NNReal

set_option autoImplicit false

private noncomputable def vel : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • EuclideanSpace.single 0 1

private noncomputable def traj (u : ℝ) : EuclideanSpace ℝ (Fin 3) := u • vel

private lemma norm_vel : ‖vel‖ = 1 / 2 := by
  have h1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [vel, norm_smul, h1]; norm_num

private lemma traj_lipschitz : LipschitzWith ⟨1 / 2, by norm_num⟩ traj :=
  LipschitzWith.of_dist_le_mul fun a b => by
    show dist (a • vel) (b • vel) ≤ (1 / 2 : ℝ) * dist a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, norm_vel, Real.norm_eq_abs, Real.dist_eq, mul_comm]

private lemma traj_hasDerivAt (u : ℝ) : HasDerivAt traj vel u := by
  unfold traj
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ vel).hasFDerivAt (x := u)).hasDerivAt
  rwa [ContinuousLinearMap.toSpanSingleton_apply_one] at h

private lemma deriv_traj : deriv traj = fun _ => vel := funext fun u => (traj_hasDerivAt u).deriv

private noncomputable def obs : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1

private lemma obs_off (s : ℝ) : obs ≠ traj s := by
  intro h
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  simp [obs, traj, vel] at this

-- Non-vacuity: a charge at speed 1/2 (c = 1), observed from a point off its line.
example (t : ℝ) :
    ((1 : ℝ) ^ 2)⁻¹ * deriv (fun τ => lwScalarField traj obs 1 1 1 τ) t +
      ∑ i, deriv (fun r : ℝ =>
        lwVectorField traj (obs + r • EuclideanSpace.single i (1 : ℝ)) 1 1 1 t i) 0 = 0 :=
  lw_lorenz_gauge traj obs 1 one_pos one_pos (by show (1 / 2 : ℝ) < 1; norm_num) traj_lipschitz
    (fun u => (traj_hasDerivAt u).differentiableAt)
    (by rw [deriv_traj]; exact differentiableAt_const _) (obs_off _)

-- Known answer: a static charge has vanishing vector potential.
example (x : EuclideanSpace ℝ (Fin 3)) (c ε₀ q t : ℝ) :
    lwVectorField (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x c ε₀ q t = 0 := by
  simp [lwVectorField]

end CoelestisTest.Electromagnetism.LWGaugeTest
