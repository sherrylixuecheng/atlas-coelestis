import CoelestisStatements.SolidElectronic.WannierStripOverlap

/-!
# BS-10 · Uniform projector strip for a simple band of a finite Bloch matrix

The momentum is one-dimensional with period 2π and the orbital dimension
is arbitrary and finite. The Hamiltonian entries and selected eigenvalue
branch are entire and periodic. At each real momentum the Hamiltonian is
diagonalizable, and the selected eigenvalue is distinct from all other
diagonal entries. The real-axis diagonalizations need no regularity.
The adjugate of the shifted Hamiltonian is a nonzero scalar multiple
of the selected spectral projector there. Periodic compactness keeps its
trace nonzero in a strip, so division gives a holomorphic continuation.
Construction of the eigenvalue branch and the continuum Schrödinger
fiber problem are separate.

Catalogue parent BS-10. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix BigOperators

namespace Coelestis.SolidElectronic

/-- Normalized adjugate at the supplied band energy. Its use as a projector
requires the trace to be nonzero. -/
noncomputable def wannierAdjugateProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (E : ℂ) : Matrix ι ι ℂ :=
  let A := (H - E • (1 : Matrix ι ι ℂ)).adjugate
  A.trace⁻¹ • A

theorem wannier_simple_band_adjugate_strip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ℂ → Matrix ι ι ℂ) (E : ℂ → ℂ) (k : ι)
    (hH : ∀ i j, Differentiable ℂ (fun z => H z i j)) (hE : Differentiable ℂ E)
    (hHp : Function.Periodic H (2 * Real.pi : ℂ))
    (hEp : Function.Periodic E (2 * Real.pi : ℂ))
    (hSimple : ∀ x : ℝ, ∃ (U V : Matrix ι ι ℂ) (ε : ι → ℂ),
      U * V = 1 ∧ V * U = 1 ∧ H x = U * diagonal ε * V ∧
      ε k = E x ∧ ∀ j ≠ k, ε j ≠ E x) :
    let P := fun z => wannierAdjugateProjector (H z) (E z)
    Function.Periodic P (2 * Real.pi : ℂ) ∧
      (∀ x : ℝ, P x * P x = P x ∧ (P x).trace = 1 ∧ H x * P x = E x • P x) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, |z.im| ≤ d →
        ∀ i j, DifferentiableAt ℂ (fun w => P w i j) z := by
  sorry

end Coelestis.SolidElectronic
