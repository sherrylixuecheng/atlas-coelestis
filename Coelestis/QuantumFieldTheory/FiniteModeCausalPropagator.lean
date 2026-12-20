import Mathlib

/-!
# QF-01 · finite-mode causal kernel

This module supplies the finite-mode algebraic layer used before constructing the
continuum Klein–Gordon propagator.  Each mode carries its own antisymmetric kernel
and causal-support statement.  The finite sum inherits both properties, so a
mode truncation can be used in the CCR without silently assuming the continuum
Green kernel exists.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

structure FiniteModeCausalKernel (X : Type*) (n : ℕ) where
  mode : Fin n → X → X → ℝ
  antisymm : ∀ i x y, mode i y x = - mode i x y
  supported : ∀ {x y : X}, x ≠ y → ∀ i, mode i x y = 0

noncomputable def finiteModeKernel {X : Type*} {n : ℕ}
    (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ) (x y : X) : ℝ :=
  ∑ i, w i * K.mode i x y

theorem finiteModeKernel_antisymm {X : Type*} {n : ℕ}
    (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ) (x y : X) :
    finiteModeKernel K w y x = - finiteModeKernel K w x y := by
  classical
  unfold finiteModeKernel
  rw [Finset.sum_congr rfl (fun i _ => ?_)]
  · rw [← Finset.sum_neg_distrib]
    rfl
  · intro i hi
    rw [K.antisymm]
    ring

theorem finiteModeKernel_supported {X : Type*} {n : ℕ}
    (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ)
    {x y : X} (hxy : x ≠ y) :
    finiteModeKernel K w x y = 0 := by
  classical
  unfold finiteModeKernel
  apply Finset.sum_eq_zero
  intro i hi
  rw [K.supported hxy i, mul_zero]

theorem finiteModeKernel_equal_time {X : Type*} {n : ℕ}
    (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ) (x : X) :
    finiteModeKernel K w x x = 0 := by
  rw [finiteModeKernel_supported K w (by exact fun h => h rfl)]

end Coelestis.QuantumFieldTheory
