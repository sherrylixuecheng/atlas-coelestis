import Coelestis.QuantumFieldTheory.FiniteModeKGDirectSumCCR

/-!
# QF-01 · summable spectral limit of causal CCR kernels

This module records the passage from finite spectral truncations to a
pointwise summable mode family.  Antisymmetry and the support law are proved
before any continuum interpretation is made.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

structure SummableKGFamily (ι X : Type*) where
  weight : ι → ℝ
  modeKernel : ι → X → X → ℝ
  summable : ∀ x y, Summable (fun i => weight i * modeKernel i x y)
  mode_antisymm : ∀ i x y, modeKernel i y x = - modeKernel i x y
  mode_supported : ∀ {x y : X}, x ≠ y → ∀ i, modeKernel i x y = 0

noncomputable def SummableKGFamily.kernel {ι X : Type*}
    (F : SummableKGFamily ι X) (x y : X) : ℝ :=
  ∑' i, F.weight i * F.modeKernel i x y

theorem SummableKGFamily.kernel_antisymm {ι X : Type*}
    (F : SummableKGFamily ι X) (x y : X) :
    F.kernel y x = - F.kernel x y := by
  unfold SummableKGFamily.kernel
  rw [← tsum_neg]
  apply tsum_congr
  intro i
  rw [F.mode_antisymm]
  ring

theorem SummableKGFamily.kernel_supported {ι X : Type*}
    (F : SummableKGFamily ι X) {x y : X} (hxy : x ≠ y) :
    F.kernel x y = 0 := by
  unfold SummableKGFamily.kernel
  apply tsum_eq_zero
  intro i
  rw [F.mode_supported hxy i, mul_zero]

noncomputable def SummableKGFamily.toCausalPropagator
    {ι X : Type*} (F : SummableKGFamily ι X) : CausalPropagator X where
  kernel := F.kernel
  antisymm := F.kernel_antisymm
  spacelike_zero := by
    intro x y hxy
    exact F.kernel_supported hxy

theorem SummableKGFamily.ccr_zero_of_distinct {ι X : Type*}
    (F : SummableKGFamily ι X) {x y : X} (hxy : x ≠ y) :
    (F.toCausalPropagator).kernel x y = 0 := by
  exact F.kernel_supported hxy

end Coelestis.QuantumFieldTheory
