import Coelestis.QuantumFieldTheory.FiniteModeKGDirectSum
import Coelestis.QuantumFieldTheory.FiniteModeCCRAssembly

/-!
# QF-01 · direct-sum finite-mode CCR propagator

The spectral truncation is allowed to contain different frequencies.  Each
component has its own discrete Klein--Gordon equation, while the CCR kernel is
assembled only after imposing the modewise causal-support law.  This keeps the
spectral decomposition explicit instead of pretending that a heterogeneous
sum solves one scalar operator.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

structure CausalFiniteKGFamily (X : Type*) (n : ℕ) extends FiniteKGFamily n where
  modeKernel : Fin n → X → X → ℝ
  mode_antisymm : ∀ i x y, modeKernel i y x = - modeKernel i x y
  mode_supported : ∀ {x y : X}, x ≠ y → ∀ i, modeKernel i x y = 0

def CausalFiniteKGFamily.kernel {X : Type*} {n : ℕ}
    (F : CausalFiniteKGFamily X n) (x y : X) : ℝ :=
  ∑ i, F.weights i * F.modeKernel i x y

theorem CausalFiniteKGFamily.kernel_antisymm {X : Type*} {n : ℕ}
    (F : CausalFiniteKGFamily X n) (x y : X) :
    F.kernel y x = - F.kernel x y := by
  classical
  unfold CausalFiniteKGFamily.kernel
  apply Finset.sum_congr rfl
  intro i hi
  rw [F.mode_antisymm]
  ring

theorem CausalFiniteKGFamily.kernel_supported {X : Type*} {n : ℕ}
    (F : CausalFiniteKGFamily X n) {x y : X} (hxy : x ≠ y) :
    F.kernel x y = 0 := by
  classical
  unfold CausalFiniteKGFamily.kernel
  apply Finset.sum_eq_zero
  intro i hi
  rw [F.mode_supported hxy i, mul_zero]

noncomputable def CausalFiniteKGFamily.toCausalPropagator
    {X : Type*} {n : ℕ} (F : CausalFiniteKGFamily X n) : CausalPropagator X where
  kernel := F.kernel
  antisymm := F.kernel_antisymm
  spacelike_zero := by
    intro x y hxy
    exact F.kernel_supported hxy

theorem CausalFiniteKGFamily.ccr_antisymm {X : Type*} {n : ℕ}
    (F : CausalFiniteKGFamily X n) (x y : X) :
    (F.toCausalPropagator).kernel y x =
      - (F.toCausalPropagator).kernel x y := by
  exact F.kernel_antisymm x y

theorem CausalFiniteKGFamily.ccr_zero_of_distinct {X : Type*} {n : ℕ}
    (F : CausalFiniteKGFamily X n) {x y : X} (hxy : x ≠ y) :
    (F.toCausalPropagator).kernel x y = 0 := by
  exact F.kernel_supported hxy

end Coelestis.QuantumFieldTheory
