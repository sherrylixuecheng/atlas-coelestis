import Coelestis.QuantumFieldTheory.FiniteModeCausalPropagator
import Coelestis.QuantumFieldTheory.KleinGordonCausalCCR

/-!
# QF-01 · finite-mode CCR assembly

A finite causal mode truncation induces the abstract causal propagator used by the
CCR layer.  The construction keeps antisymmetry and support as proved data.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Package a finite mode kernel as the causal propagator used by the CCR layer. -/
noncomputable def FiniteModeCausalKernel.toCausalPropagator
    {X : Type*} {n : ℕ} (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ) :
    CausalPropagator X where
  kernel := finiteModeKernel K w
  antisymm := finiteModeKernel_antisymm K w
  spacelike_zero := by
    intro x y hxy
    exact finiteModeKernel_supported K w hxy

/-- The finite-mode CCR pairing is antisymmetric and vanishes on the support complement. -/
theorem finiteModeCCR_antisymm
    {X : Type*} {n : ℕ} (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ)
    (x y : X) :
    (FiniteModeCausalKernel.toCausalPropagator K w).kernel y x =
      - (FiniteModeCausalKernel.toCausalPropagator K w).kernel x y := by
  exact causal_commutator_antisymm (FiniteModeCausalKernel.toCausalPropagator K w) x y

theorem finiteModeCCR_zero_of_distinct
    {X : Type*} {n : ℕ} (K : FiniteModeCausalKernel X n) (w : Fin n → ℝ)
    {x y : X} (hxy : x ≠ y) :
    (FiniteModeCausalKernel.toCausalPropagator K w).kernel x y = 0 := by
  exact causal_commutator_zero_of_spacelike
    (FiniteModeCausalKernel.toCausalPropagator K w) hxy

end Coelestis.QuantumFieldTheory
