import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Routh reduction: cyclic momentum inversion and reconstruction (CM-24)

Theory: for a Lagrangian quadratic in the cyclic velocities,
`L(q, q̇, ṡ) = (1/2) ṡᵀ A(q) ṡ + ṡᵀ B(q) q̇ + L₀(q, q̇)` with `k` cyclic coordinates `s` and
`n` noncyclic coordinates `q`, the cyclic momenta are `p = ∂L/∂ṡ = A ṡ + B q̇` (for symmetric
`A`), the momentum equation can be solved for the cyclic velocities exactly when the cyclic
Hessian `A` is nonsingular, `ṡ = A⁻¹ (p − B q̇)`, and at fixed momentum the cyclic coordinates
are reconstructed by integrating this velocity: `s(t) = s(0) + ∫₀ᵗ A⁻¹ (p − B q̇)`.

Setting and assumptions (explicit hypotheses):
* finite dimensions, real matrices `A : Matrix (Fin k) (Fin k) ℝ`, `B : Matrix (Fin k) (Fin n) ℝ`;
* the momentum formula is derived at a fixed noncyclic state (`A`, `B`, `L₀` evaluated there)
  as a directional derivative in the cyclic velocity, assuming `Aᵀ = A`;
* inversion assumes `det A ≠ 0`;
* reconstruction takes `A t`, `B t`, `qdot t` to be `A(q(t))`, `B(q(t))`, `q̇(t)` along a given
  reduced motion, `det (A t) ≠ 0` for all `t`, a constant momentum `p` (conserved by CM-24.1),
  a cyclic trajectory `s` with derivative `sdot` everywhere, and `sdot` continuous.

Version: algebraic inversion and integral reconstruction with state-dependent cyclic inertia.

Not covered: the reduced Euler–Lagrange equation of the Routhian for arbitrary numbers of
coordinates; smooth dependence of `A⁻¹` on `q` (continuity of the reconstructed velocity is
assumed, not derived); Lagrangians that are not quadratic in the cyclic velocities.

Catalogue parent: CM-24 (Atlas extension CM-46 covers a single cyclic coordinate with
constant inertia). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

/-- The part of a Routh-type Lagrangian at a fixed noncyclic state `(q, q̇)` as a function of
the cyclic velocity: `(1/2) ṡᵀ A ṡ + ṡᵀ B q̇ + L₀`. -/
noncomputable def routhCyclicLagrangian {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (L0 : ℝ) (sdot : Fin k → ℝ) (qdot : Fin n → ℝ) : ℝ :=
  1 / 2 * (sdot ⬝ᵥ (A *ᵥ sdot)) + sdot ⬝ᵥ (B *ᵥ qdot) + L0

/-- Cyclic momentum: for symmetric `A`, the derivative of the Lagrangian in the cyclic
velocity along any direction `w` is `(A ṡ + B q̇) ⬝ w`, so `p = A ṡ + B q̇`. -/
theorem routh_cyclic_momentum {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (hSymm : Aᵀ = A) (L0 : ℝ) (sdot w : Fin k → ℝ)
    (qdot : Fin n → ℝ) :
    HasDerivAt (fun ε : ℝ => routhCyclicLagrangian A B L0 (sdot + ε • w) qdot)
      ((A *ᵥ sdot + B *ᵥ qdot) ⬝ᵥ w) 0 := by
  have hCross : w ⬝ᵥ (A *ᵥ sdot) = sdot ⬝ᵥ (A *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSymm, dotProduct_comm]
  have hExpand : (fun ε : ℝ => routhCyclicLagrangian A B L0 (sdot + ε • w) qdot) =
      fun ε => routhCyclicLagrangian A B L0 sdot qdot +
        ε * (sdot ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ (B *ᵥ qdot)) + ε * (ε * (1 / 2 * (w ⬝ᵥ (A *ᵥ w)))) := by
    funext ε
    simp only [routhCyclicLagrangian, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    linear_combination (ε / 2) * hCross
  rw [hExpand]
  have hId : HasDerivAt (fun ε : ℝ => ε) 1 0 := hasDerivAt_id' 0
  have hPoly := ((hasDerivAt_const (x := (0 : ℝ))
      (c := routhCyclicLagrangian A B L0 sdot qdot)).add
      (hId.mul_const (sdot ⬝ᵥ (A *ᵥ w) + w ⬝ᵥ (B *ᵥ qdot)))).add
      (hId.mul (hId.mul_const (1 / 2 * (w ⬝ᵥ (A *ᵥ w)))))
  refine hPoly.congr_deriv ?_
  rw [add_dotProduct, dotProduct_comm (B *ᵥ qdot) w, dotProduct_comm (A *ᵥ sdot) w, hCross]
  ring

/-- Momentum inversion: with a nonsingular cyclic Hessian `A`, the momentum equation
`A ṡ + B q̇ = p` holds exactly when `ṡ = A⁻¹ (p − B q̇)`. -/
theorem routh_cyclic_velocity_iff {k n : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) (hDet : A.det ≠ 0) (p sdot : Fin k → ℝ)
    (qdot : Fin n → ℝ) :
    A *ᵥ sdot + B *ᵥ qdot = p ↔ sdot = A⁻¹ *ᵥ (p - B *ᵥ qdot) := by
  have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hDet
  constructor
  · rintro rfl
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hUnit, one_mulVec]
  · rintro rfl
    rw [mulVec_mulVec, mul_nonsing_inv A hUnit, one_mulVec, sub_add_cancel]

/-- Reconstruction: at constant cyclic momentum `p`, the cyclic coordinates are recovered from
the reduced motion by `s(t) = s(0) + ∫₀ᵗ A⁻¹ (p − B q̇)`. -/
theorem routh_cyclic_reconstruction {k n : ℕ} (A : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (B : ℝ → Matrix (Fin k) (Fin n) ℝ) (hDet : ∀ t, (A t).det ≠ 0) (p : Fin k → ℝ)
    (qdot : ℝ → Fin n → ℝ) (s sdot : ℝ → Fin k → ℝ)
    (hs : ∀ t, HasDerivAt s (sdot t) t) (hCont : Continuous sdot)
    (hMomentum : ∀ t, A t *ᵥ sdot t + B t *ᵥ qdot t = p) (t : ℝ) :
    s t = s 0 + ∫ τ in (0 : ℝ)..t, (A τ)⁻¹ *ᵥ (p - B τ *ᵥ qdot τ) := by
  have hVel : ∀ τ, sdot τ = (A τ)⁻¹ *ᵥ (p - B τ *ᵥ qdot τ) := fun τ =>
    (routh_cyclic_velocity_iff (A τ) (B τ) (hDet τ) p (sdot τ) (qdot τ)).mp (hMomentum τ)
  have hInt : (∫ τ in (0 : ℝ)..t, (A τ)⁻¹ *ᵥ (p - B τ *ᵥ qdot τ)) =
      ∫ τ in (0 : ℝ)..t, sdot τ :=
    intervalIntegral.integral_congr fun τ _ => (hVel τ).symm
  rw [hInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hs τ)
    (hCont.intervalIntegrable 0 t)]
  abel

end Coelestis.ClassicalMechanics
