import PhyslibAlpha.QuantumMechanics.Hydrogen.PauliSpectrum

/-!
# AM-62 · Exact Bohr degeneracy `n²` for an irreducible Pauli system

Pauli's algebraic treatment of hydrogen works on a space of bound states at one energy
`E < 0`. There the angular momentum `L` and the rescaled Runge–Lenz vector `K = A / √(-2mE)`
give two commuting copies `J₊ = (L + K) / 2ℏ` and `J₋ = (L - K) / 2ℏ` of `su(2)` with equal
Casimirs. If no proper nonzero subspace is invariant under all components of `L` and `A`,
the space is the single `so(4)` multiplet `(j, j)`, so it has dimension `(2j + 1)²`.

Setting and assumptions: the abstract Pauli system of PhyslibAlpha
(`PhyslibAlpha.Hydrogen.PauliSystem`, three dimensions, the hydrogen commutation relations
with `ε → 0`, `L · A = 0` and the `A²` relation) on a complex vector space. The headline
theorem assumes the space is finite-dimensional, nonzero, that `H = E` with `E < 0` holds on
all of it, and the irreducibility hypothesis `PauliIrreducible`. The eigenspace version
assumes the eigenspace of `H` at `E < 0` is nonzero and finite-dimensional and that the
restricted system is irreducible.

Version: the dimension is the `0`-based level count `(n + 1)²` at the Bohr level
`E = Hy.energyLevel n = -m k² / (2 ℏ² (n + 1)²)`, i.e. `N²` for the principal quantum number
`N = n + 1`. The upstream result `PauliSystem.exists_energyLevel_le_finrank` gives only the
lower bound `(n + 1)² ≤ dim`; irreducibility gives equality. Without irreducibility equality
fails: two copies of one Bohr level form a Pauli system of dimension `2 (n + 1)²` (the test
file checks that such a doubled system is not irreducible).

Proof sketch: if both `J₊` and `J₋` have nonzero `z` components they are commuting
`sl₂`-triples; a common primitive vector of weights `n₁`, `n₂` exists, the equal Casimirs give
`n₁ = n₂ = n`, and the lowering grid of `(n + 1)²` vectors is linearly independent. Its span
is invariant under both triples, hence under `L = ℏ (J₊ + J₋)` and `A = ℏ κ (J₊ - J₋)`, so it
is the whole space. If a `z` component vanishes, the common Casimir is zero, `E` is the
ground level and a nonzero vector annihilated by `L` and `A` spans the whole space.

Not covered: that the actual hydrogen operators (the Physlib regularized `L`, `A`, `H` at
`ε → 0`) form a Pauli system on a space of bound states, and that each hydrogen bound-state
eigenspace is irreducible. These are the remaining parts of AM-03.

Catalogue id: AM-62 (extension of AM-03). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open PhyslibAlpha PhyslibAlpha.Hydrogen QuantumMechanics Constants

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Hy : HydrogenAtom 3}

/-- A Pauli system is irreducible when the only subspaces invariant under every component of
the angular momentum `L` and of the Runge–Lenz vector `A` are `⊥` and `⊤`. -/
def PauliIrreducible (P : PauliSystem V Hy) : Prop :=
  ∀ W : Submodule ℂ V, (∀ i, ∀ v ∈ W, P.L i v ∈ W) → (∀ i, ∀ v ∈ W, P.A i v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- **Exact Pauli degeneracy.** On a nonzero finite-dimensional space on which `H = E < 0`,
an irreducible Pauli system has `E` equal to a Bohr level `E = -m k² / (2 ℏ² (n + 1)²)` and
dimension exactly `(n + 1)²`. -/
theorem pauli_irreducible_finrank_eq [FiniteDimensional ℂ V] [Nontrivial V]
    (P : PauliSystem V Hy) {E : ℝ} (hE : E < 0) (hH : P.H = (E : ℂ) • 1)
    (hIrr : PauliIrreducible P) :
    ∃ n : ℕ, E = Hy.energyLevel n ∧ Module.finrank ℂ V = (n + 1) ^ 2 := by
  sorry

/-- **Exact Pauli degeneracy on an eigenspace.** If the eigenspace of `H` at `E < 0` is nonzero
and finite-dimensional and the restricted Pauli system is irreducible, then `E` is a Bohr level
`E = -m k² / (2 ℏ² (n + 1)²)` and the eigenspace has dimension exactly `(n + 1)²`. -/
theorem pauli_eigenspace_irreducible_finrank_eq (P : PauliSystem V Hy) {E : ℝ} (hE : E < 0)
    [FiniteDimensional ℂ (P.H.eigenspace (E : ℂ))] (hne : P.H.eigenspace (E : ℂ) ≠ ⊥)
    (hIrr : PauliIrreducible (P.restrictEigenspace (E : ℂ))) :
    ∃ n : ℕ, E = Hy.energyLevel n ∧
      Module.finrank ℂ (P.H.eigenspace (E : ℂ)) = (n + 1) ^ 2 := by
  sorry

end Coelestis.AMOPhysics
