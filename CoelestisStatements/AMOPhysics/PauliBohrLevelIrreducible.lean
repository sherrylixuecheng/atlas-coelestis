import CoelestisStatements.AMOPhysics.PauliIrreducibleDegeneracy

/-!
# AM-03 · A Pauli system of exact Bohr dimension is irreducible

AM-62 proves that an irreducible finite-dimensional Pauli system at energy `E < 0` has dimension
`(n + 1)²`. This module proves the converse: if `H = E_n` on a space of dimension `(n + 1)²`, no
proper nonzero subspace is invariant under `L` and `A`. Together they characterize irreducibility
by the dimension.

Setting and assumptions: the abstract Pauli system of PhyslibAlpha, `H = E` with `E < 0` on the
whole finite-dimensional space, and `k ≠ 0` so that distinct Bohr levels have distinct energies.
Not covered: that the hydrogen differential operators on their bound states form a Pauli system.

Proof sketch: `L`, `A` and the scalar `H` restrict to a nonzero invariant subspace `W`. The
restricted system has some Bohr level `m` with `E = E_m` and `dim W ≥ (m + 1)²`. Injectivity of the
Bohr levels gives `m = n`, so `W` has full dimension.

Catalogue id: AM-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Hy : HydrogenAtom 3}

/-- A Pauli system at the Bohr level `n` whose dimension is `(n + 1)²` is irreducible. -/
theorem pauli_irreducible_of_finrank_eq [FiniteDimensional ℂ V] (P : PauliSystem V Hy)
    (hk : Hy.k ≠ 0) {n : ℕ} (hH : P.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1)
    (hDim : Module.finrank ℂ V = (n + 1) ^ 2) : PauliIrreducible P := by
  sorry

/-- At a Bohr level, irreducibility is equivalent to the dimension `(n + 1)²`. -/
theorem pauli_irreducible_iff_finrank_eq [FiniteDimensional ℂ V] [Nontrivial V]
    (P : PauliSystem V Hy) (hk : Hy.k ≠ 0) {n : ℕ}
    (hH : P.H = ((Hy.energyLevel n : ℝ) : ℂ) • 1) :
    PauliIrreducible P ↔ Module.finrank ℂ V = (n + 1) ^ 2 := by
  sorry

end Coelestis.AMOPhysics
