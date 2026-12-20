import Coelestis.GeneralRelativity.LovelockDimensionCutoff

/-!
# GR-15 supplement · Four-dimensional quadratic Lovelock vanishing

This module specializes the general finite-coordinate dimension cutoff to the
quadratic Lovelock component in four dimensions.
-/

set_option autoImplicit false
namespace Coelestis.GeneralRelativity
open scoped BigOperators
noncomputable def quadraticLovelockComponent
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  lovelockTensorComponent 2 R a b

theorem quadratic_lovelock_component_eq_zero
    (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) :
    quadraticLovelockComponent R a b = 0 := by
  unfold quadraticLovelockComponent
  exact lovelockTensorComponent_eq_zero_of_lt (by decide) R a b
end Coelestis.GeneralRelativity
