import Coelestis.Electromagnetism.LienardWiechertWave

/-! EL-14.16–EL-14.17 non-vacuity (a charge at half the light speed) and known answers for the
coordinate identification with Physlib's `Space 3`. -/

namespace CoelestisTest.Electromagnetism.LWWaveTest

open Coelestis.Electromagnetism MeasureTheory TopologicalSpace
open scoped NNReal Distributions Laplacian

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
    ∫ x, ∫ t, (((1 ^ 2 : ℝ)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwScalarField traj x 1 1 1 t : ℂ) =
      ((1 / 1 : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (traj s)) :=
  lw_scalar_wave_equation traj 1 one_pos one_pos (by show (1 / 2 : ℝ) < 1; norm_num) traj_lipschitz
    traj_differentiable ψ

-- Non-vacuity of the vector equation for the same charge, with c = 2 and ε₀ = 1.
example (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) (i : Fin 3) :
    ∫ x, ∫ t, (((2 ^ 2 : ℝ)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) * (lwVectorField traj x 2 1 3 t i : ℂ) =
      ((3 / (1 * 2 ^ 2) : ℝ) : ℂ) * ∫ s, ψ (s, lwSpace (traj s)) * (deriv traj s i : ℂ) :=
  lw_vector_wave_equation traj 3 (by norm_num) one_pos (by show (1 / 2 : ℝ) < 2; norm_num) traj_lipschitz
    traj_differentiable i ψ

-- Known answer: `lwSpace` keeps the coordinates.
example (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : lwSpace x i = x i :=
  Space.basis_repr_symm_apply x i

-- Known answer: `lwSpace` is an isometry, so `‖x - z‖` is the same distance in `Space 3`.
example (x y : EuclideanSpace ℝ (Fin 3)) : ‖lwSpace x - lwSpace y‖ = ‖x - y‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

-- Known answer: the source side for a static charge at the origin is `(q/ε₀) ∫ ψ(s, 0) ds`.
example (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) :
    ∫ x, ∫ t, (((1 ^ 2 : ℝ)⁻¹ : ℝ) • deriv (deriv fun τ => ψ (τ, lwSpace x)) t -
        Δ (fun y => ψ (t, y)) (lwSpace x)) *
        (lwScalarField (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) x 1 2 5 t : ℂ) =
      ((5 / 2 : ℝ) : ℂ) * ∫ s, ψ (s, 0) := by
  have h := lw_scalar_wave_equation (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) (k := 0) 5 one_pos
    (by norm_num : (0 : ℝ) < 2) (by norm_num) (LipschitzWith.const _) (differentiable_const _) ψ
  simpa using h

end CoelestisTest.Electromagnetism.LWWaveTest
