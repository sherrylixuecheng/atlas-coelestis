import Coelestis.ClassicalMechanics.RouthMatrixReconstruction

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

private lemma uniform_cyclic_motion (s0 c : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => s0 + τ • c) c t :=
  (((hasDerivAt_id' t).smul_const c).const_add s0).congr_deriv (one_smul ℝ c)

/-- Non-vacuity witness for reconstruction: two cyclic coordinates with identity inertia, no
gyroscopic coupling and constant momentum `c`, moving uniformly as `s(τ) = s₀ + τ c`. -/
example (s0 c : Fin 2 → ℝ) (t : ℝ) :
    s0 + t • c = s0 + (0 : ℝ) • c +
      ∫ τ in (0 : ℝ)..t, (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ
        (c - (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ (fun _ => (0 : ℝ))) :=
  routh_cyclic_reconstruction (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ => (0 : Matrix (Fin 2) (Fin 1) ℝ)) (fun _ => by simp [Matrix.det_one]) c
    (fun _ _ => 0) (fun τ => s0 + τ • c) (fun _ => c) (uniform_cyclic_motion s0 c)
    continuous_const (fun _ => by simp [Matrix.one_mulVec, Matrix.zero_mulVec]) t

/-- The symmetry hypothesis of the momentum formula holds for the identity inertia. -/
example (sdot w : Fin 2 → ℝ) (qdot : Fin 1 → ℝ) :
    HasDerivAt (fun ε : ℝ => routhCyclicLagrangian (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (sdot + ε • w) qdot)
      (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ sdot + (0 : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ qdot) ⬝ᵥ w)
      0 :=
  routh_cyclic_momentum 1 0 transpose_one 0 sdot w qdot

/-- Known answer: with `A = (2)`, `B = (3)`, `ṡ = q̇ = 1` and `L₀ = 0`,
`(1/2)·2 + 3 = 4`. -/
example : routhCyclicLagrangian (Matrix.of fun _ _ => (2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ)
    (Matrix.of fun _ _ => (3 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun _ => 1) (fun _ => 1) = 4 := by
  norm_num [routhCyclicLagrangian, dotProduct, mulVec]

end Coelestis.ClassicalMechanics
