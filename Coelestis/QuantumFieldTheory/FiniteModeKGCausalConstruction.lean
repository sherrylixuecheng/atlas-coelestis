import Coelestis.QuantumFieldTheory.FiniteModeCausalPropagator

/-!
# QF-01 · finite Klein–Gordon mode kernel

A finite collection of positive-frequency modes gives an explicit causal kernel.
The mode weights and frequencies are supplied, while antisymmetry and equal-time
vanishing are proved from the sine kernel itself.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

noncomputable def finiteKGKernel {X : Type*} {n : ℕ}
    (phase : Fin n → X → ℝ) (frequency : Fin n → ℝ)
    (w : Fin n → ℝ) (x y : X) : ℝ :=
  ∑ i, w i * Real.sin (frequency i * (phase i x - phase i y))

theorem finiteKGKernel_antisymm {X : Type*} {n : ℕ}
    (phase : Fin n → X → ℝ) (frequency w : Fin n → ℝ) (x y : X) :
    finiteKGKernel phase frequency w y x = - finiteKGKernel phase frequency w x y := by
  classical
  unfold finiteKGKernel
  apply Finset.sum_congr rfl
  intro i hi
  rw [show frequency i * (phase i y - phase i x) =
      -(frequency i * (phase i x - phase i y)) by ring]
  rw [Real.sin_neg]
  ring

theorem finiteKGKernel_equal_time {X : Type*} {n : ℕ}
    (phase : Fin n → X → ℝ) (frequency w : Fin n → ℝ) (x : X) :
    finiteKGKernel phase frequency w x x = 0 := by
  classical
  unfold finiteKGKernel
  simp

end Coelestis.QuantumFieldTheory
