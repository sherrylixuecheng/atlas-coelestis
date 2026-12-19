import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# QA-35 · Complex one-channel GKLS support leakage

For a Hermitian projection Q and a density matrix written RR† with support
orthogonal to Q, the Hamiltonian commutator and the anticommutator loss terms
have zero Q-weighted trace. The gain term equals tr((QLR)(QLR)†). Its real part
is nonnegative, which gives the complex instantaneous leakage statement for
one channel rather than restricting to real transposes.
-/

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

/-- Single-channel dissipator plus a coherent commutator. -/
noncomputable def gklsSingleChannel {n : Type*} [Fintype n]
    (K L ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (-Complex.I) • (K * ρ - ρ * K) +
    (L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L)))

/-- Complex trace identity for instantaneous leakage through a Hermitian support projector. -/
theorem complex_gkls_single_leakage {n : Type*} [Fintype n]
    (Q K L R : Matrix n n ℂ) (hQ : Q * Q = Q) (hHerm : Qᴴ = Q)
    (hLeft : Q * (R * Rᴴ) = 0) (hRight : R * Rᴴ * Q = 0) :
    trace (Q * gklsSingleChannel K L (R * Rᴴ)) =
      trace ((Q * L * R) * (Q * L * R)ᴴ) ∧
      0 ≤ (trace (Q * gklsSingleChannel K L (R * Rᴴ))).re := by
  sorry

end Coelestis.AdvancedQuantum
