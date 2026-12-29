import Coelestis.Electromagnetism.LienardWiechertJoint

/-! EL-14.20 and the joint-integral forms: non-vacuity (a charge at half the light speed) and a
known answer (the Coulomb potential `q / (4π ε₀ ‖x‖)` of a static charge is locally integrable on
space-time). -/

namespace CoelestisTest.Electromagnetism.LWJointTest

open Coelestis.Electromagnetism MeasureTheory TopologicalSpace
open scoped NNReal Distributions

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

private lemma traj_differentiable : Differentiable ℝ traj := fun _ =>
  (differentiableAt_id.smul_const vel)

-- Non-vacuity: a charge moving at speed 1/2 with c = 1 has locally integrable potentials.
example : LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwScalarField traj p.1 1 1 1 p.2) ∧
    LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => lwVectorField traj p.1 1 1 1 p.2) :=
  lw_potentials_locallyIntegrable traj 1 one_pos one_pos (by show (1 / 2 : ℝ) < 1; norm_num)
    traj_lipschitz traj_differentiable

-- Non-vacuity of the joint gauge identity for the same charge.
example (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      ((((1 ^ 2 : ℝ)⁻¹ * lwScalarField traj p.1 1 1 1 p.2 : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace p.1)) p.2 +
      ∑ i, (lwVectorField traj p.1 1 1 1 p.2 i : ℂ) *
        deriv (fun r : ℝ => ψ (p.2, lwSpace (p.1 + r • EuclideanSpace.single i (1 : ℝ)))) 0) = 0 :=
  lw_lorenz_gauge_distrib_joint traj 1 one_pos one_pos (by show (1 / 2 : ℝ) < 1; norm_num)
    traj_lipschitz traj_differentiable ψ

-- Known answer: the static Coulomb potential `5 / (4π · 2 · ‖x‖)` (charge 5, ε₀ = 2, at the
-- origin) is locally integrable on space-time, as a consequence of EL-14.20.
example : LocallyIntegrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
    5 / (4 * Real.pi * 2 * ‖p.1‖)) := by
  have h := (lw_potentials_locallyIntegrable (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) (k := 0)
    (c := 3) (ε₀ := 2) 5 (by norm_num) (by norm_num) (by norm_num) (LipschitzWith.const _)
    (differentiable_const _)).1
  convert h using 2 with p
  simp [lwScalarField]

end CoelestisTest.Electromagnetism.LWJointTest
