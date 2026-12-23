import Mathlib

/-! Shared finite-mode Klein--Gordon kernel definition.

The statement and proof trees use this definition.  Theorems about it remain in
their respective trees so that statement contracts stay independent of proofs.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

noncomputable def finiteKGKernel {X : Type*} {n : ℕ}
    (phase : Fin n → X → ℝ) (frequency : Fin n → ℝ)
    (w : Fin n → ℝ) (x y : X) : ℝ :=
  ∑ i, w i * Real.sin (frequency i * (phase i x - phase i y))

end Coelestis.QuantumFieldTheory
