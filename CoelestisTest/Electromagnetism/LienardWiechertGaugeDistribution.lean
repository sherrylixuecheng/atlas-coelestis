import Coelestis.Electromagnetism.LienardWiechertGaugeDistribution

/-! EL-14.19 non-vacuity (a charge at half the light speed) and a known answer (a static charge,
for which the vector potential vanishes and the condition says that the time-independent
Coulomb potential has zero time derivative). -/

namespace CoelestisTest.Electromagnetism.LWGaugeDistribTest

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

-- Non-vacuity: a charge moving at speed 1/2 with c = 1 satisfies every hypothesis.
example (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, ((((1 ^ 2 : ℝ)⁻¹ * lwScalarField traj x 1 1 1 t : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace x)) t +
      ∑ i, (lwVectorField traj x 1 1 1 t i : ℂ) *
        deriv (fun r : ℝ => ψ (t, lwSpace (x + r • EuclideanSpace.single i (1 : ℝ)))) 0) = 0 :=
  lw_lorenz_gauge_distrib traj 1 one_pos one_pos (by show (1 / 2 : ℝ) < 1; norm_num)
    traj_lipschitz traj_differentiable ψ

-- Known answer: for a static charge the vector potential is zero ...
example (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    lwVectorField (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x 2 1 5 t = 0 := by
  simp [lwVectorField]

-- ... so the gauge condition reduces to `∫ dx ∫ dt Φ_static ∂ₜψ = 0`.
example (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((2 ^ 2 : ℝ)⁻¹ *
        lwScalarField (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x 2 1 5 t : ℝ) : ℂ) *
        deriv (fun τ => ψ (τ, lwSpace x)) t = 0 := by
  have h := lw_lorenz_gauge_distrib (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) (k := 0) 5
    (by norm_num : (0 : ℝ) < 2) one_pos (by norm_num) (LipschitzWith.const _)
    (differentiable_const _) ψ
  simpa [lwVectorField] using h

end CoelestisTest.Electromagnetism.LWGaugeDistribTest
