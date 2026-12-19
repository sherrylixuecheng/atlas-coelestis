import QIT.Entanglement.PPT

/-!
# QI-99 · PPT sufficiency on the correlated two-qubit subspace

Assume a two-qubit density matrix is supported on the span of |00⟩ and |11⟩.
Its partial transpose has zero diagonal entries at |01⟩ and |10⟩. Positivity
of the partial transpose forces the corresponding columns to vanish and
therefore removes the original |00⟩⟨11| coherence and its adjoint. The remaining
populations give a convex mixture of the two product basis states. This is
the sufficiency direction for this family.
-/

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder NNReal

/-- One-qubit computational basis density matrix. -/
noncomputable def qubitBasisDensity (b : Bool) : State Bool where
  matrix := Matrix.diagonal (fun i => if i = b then (1 : ℂ) else 0)
  pos := Matrix.PosSemidef.diagonal (by intro i; change 0 ≤ (if i = b then (1 : ℂ) else 0); split <;> simp)
  trace_eq_one := by cases b <;> simp [Matrix.trace]

/-- A PPT density matrix supported on |00⟩ and |11⟩ is separable. -/
theorem correlated_qubit_ppt_isSeparable (ρ : State (Bool × Bool))
    (hSupport : ∀ x y : Bool × Bool, x.1 ≠ x.2 ∨ y.1 ≠ y.2 → ρ.matrix x y = 0)
    (hPPT : IsPPT ρ) : QIT.IsSeparable.{0, 0, 0} ρ := by
  sorry

end Coelestis.QuantumInformation
