import Coelestis.ClassicalMechanics.NoetherDivergenceSymmetry

/-!
# CM-13 tests: Galilean boosts of a free particle

The free particle `L = m v²/2` on `ℝ` is invariant under Galilean boosts `ξ = t` only up to the
total derivative of `F = m q`, so the boost is a genuine divergence symmetry (not covered by
CM-13.1). Its Noether charge is `m t q̇ - m q`, the center-of-mass theorem. For the uniform
motion `q(t) = q₀ + t v₀` the charge equals `-m q₀` at every time.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.NoetherDivergenceSymmetryTest

open Matrix _root_.ClassicalMechanics ContinuousLinearMap

/-- Known-answer check of the total derivative form. -/
example : lagrangianDeriv (n := 1) 2 ![1] ![3] (5, ![7], ![11]) = 50 := by
  rw [lagrangianDeriv_apply]
  simp [dotProduct]
  norm_num

private noncomputable def proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := proj 0

private noncomputable def velocity : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  proj0.comp ((snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp (snd ℝ ℝ _))

private noncomputable def position : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
  proj0.comp ((fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp (snd ℝ ℝ _))

private lemma free_hasFDerivAt (m t : ℝ) (q v : Fin 1 → ℝ) :
    HasFDerivAt (fun p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) => m / 2 * p.2.2 0 ^ 2)
      (lagrangianDeriv 0 0 (fun _ => m * v 0)) (t, q, v) := by
  have h := ((velocity.hasFDerivAt (x := (t, q, v))).mul
    (velocity.hasFDerivAt (x := (t, q, v)))).const_mul (m / 2)
  convert h using 1
  · funext p
    simp [velocity, proj0, sq]
  · ext p
    · simp [lagrangianDeriv, velocity, proj0, dotProduct]
    · simp [lagrangianDeriv, velocity, proj0, dotProduct]
    · simp [lagrangianDeriv, velocity, proj0, dotProduct]
      ring

/-- **Center-of-mass theorem from a Galilean boost.** Every solution of the free-particle
Euler–Lagrange equation conserves `m t q̇ - m q`. -/
theorem boost_charge (m : ℝ) (γ : MotionN 1)
    (hEL : ∀ t, HasDerivAt (fun s => (fun _ : Fin 1 => m * γ.v s 0)) (0 : Fin 1 → ℝ) t)
    (s t : ℝ) :
    m * s * γ.v s 0 - m * γ.q s 0 = m * t * γ.v t 0 - m * γ.q t 0 := by
  have h := noether_divergence_symmetry (n := 1)
    (fun _ _ v => m / 2 * v 0 ^ 2) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ v => fun _ => m * v 0) (fun t q v => free_hasFDerivAt m t q v)
    (fun _ _ _ => 0) (fun _ q _ => m * q 0) (fun t _ _ => fun _ => t)
    (fun _ _ _ => 0) (fun _ _ _ => m • position)
    (fun _ _ _ => pi fun _ => fst ℝ ℝ _)
    (fun _ _ _ => hasFDerivAt_const _ _)
    (fun _ _ _ => hasFDerivAt_pi.2 fun _ => by
      exact hasFDerivAt_fst)
    (fun t q v => by
      have := (position.hasFDerivAt (x := (t, q, v))).const_mul m
      exact this)
    (fun t q v a => by simp [dotProduct, position, proj0])
    γ hEL s t
  simp [noetherCharge, dotProduct] at h
  linarith

/-- Uniform motion `q(t) = q₀ + t v₀`, a solution of the free-particle equation. -/
private noncomputable def uniform (q₀ v₀ : ℝ) : MotionN 1 where
  q t := fun _ => q₀ + t * v₀
  v _ := fun _ => v₀
  a _ := 0
  hasDerivAt_q t := hasDerivAt_pi.2 fun _ => by
    simpa using ((hasDerivAt_id t).mul_const v₀).const_add q₀
  hasDerivAt_v _ := hasDerivAt_const _ _

/-- Non-vacuity and known answer: on uniform motion the boost charge is `-m q₀` at every
time `t`. -/
example (m q₀ v₀ t : ℝ) :
    m * t * (uniform q₀ v₀).v t 0 - m * (uniform q₀ v₀).q t 0 = -m * q₀ := by
  have h := boost_charge m (uniform q₀ v₀) (fun s => by
    show HasDerivAt (fun _ => fun _ => m * v₀) 0 s
    exact hasDerivAt_const _ _) t 0
  rw [h]
  simp [uniform]

end Coelestis.ClassicalMechanics.NoetherDivergenceSymmetryTest
