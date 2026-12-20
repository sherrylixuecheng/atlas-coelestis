import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Coelestis.GeneralRelativity.LovelockDimensionCutoff

/-!
# GR-15 supplement · Four-dimensional quadratic Lovelock vanishing

The mixed Lovelock component of curvature order two uses five generalized
Kronecker-delta slots. In four coordinate dimensions every such determinant
has two equal rows, so the quadratic component vanishes for every curvature
array. This is the finite-coordinate Gauss–Bonnet dimension cutoff only.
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
