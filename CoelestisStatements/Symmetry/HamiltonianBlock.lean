import CoelestisStatements.Symmetry.IsotypicProjector
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Tactic.Module

/-!
# SY-04 · Symmetry-adapted block diagonalization of the Hamiltonian (statement)

**Theory (Wigner 1931).** Let a finite symmetry group `G` act linearly on a finite-dimensional
complex space `V` (molecular orbitals, vibrational coordinates, many-electron states), `ρ(g)` the
operator of the symmetry element `g`, and let the Hamiltonian `H : V → V` be invariant:
`H ρ(g) = ρ(g) H` for every `g`. With the character projection operators
`P_χ = (d_χ/|G|) ∑_g conj(χ(g)) ρ(g)` of SY-03:

* SY-04.1 `H` commutes with every `P_χ`;
* SY-04.2 `H` maps each isotypic component (the range of `P_χ`) into itself;
* SY-04.3 the off-diagonal blocks `P_{χ₁} H P_{χ₂}` vanish for non-isomorphic irreducibles;
* SY-04.4 for a complete set of irreducibles, `H = ∑_χ P_χ H P_χ` (block diagonal form; in a
  symmetry-adapted basis the secular determinant factorizes into one block per symmetry species);
* SY-04.5 (Schur) if the `χ`-isotypic component is itself irreducible, e.g. `χ` occurs in `V`
  exactly once, `H` is a scalar on it: one energy level of degeneracy `d_χ`;
* SY-04.6 eigenspaces of `H` are `G`-stable and mapped into themselves by every `P_χ`;
* SY-04.7 for a complete set of irreducibles every eigenvector is the sum of eigenvectors (or
  zeros) of definite symmetry with the same energy, so eigenvectors can be chosen symmetry-adapted.

**Setting and assumptions.**
* `G` finite (`[Group G] [Fintype G]`), complex scalars, representations are Mathlib's
  `Representation ℂ G V`; irreducibility is `Representation.IsIrreducible`, isomorphism is
  `Representation.Equiv`. `H` is any `ℂ`-linear map `V →ₗ[ℂ] V`; self-adjointness is not needed.
* `G`-invariance of `H` is the explicit hypothesis `hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H`.
* The physical Hamiltonian is Hermitian; these algebraic statements allow any complex-linear `H`,
  so they do not assert that its eigenvalues are real.
* `V` is finite-dimensional and the `W`'s are finite-dimensional irreducibles wherever SY-03's
  idempotency, orthogonality, completeness or range results are used (SY-04.2–SY-04.5, SY-04.7);
  SY-04.1 and SY-04.6 hold for any `σ` and any `V`.
* Completeness (SY-04.4, SY-04.7) is the same hypothesis as SY-03.5: a finite family of pairwise
  non-isomorphic irreducibles such that every finite-dimensional irreducible representation on a
  space in the universe of `V` is isomorphic to one of them.
* "Multiplicity one" in SY-04.5 is expressed as: the isotypic component equals (as a subspace) an
  irreducible subrepresentation `S` of `V`.

**Reused definitions.** `isotypicProjector`, `isotypicComponent` and SY-03.1/3/4/5/8 from
`Coelestis.Symmetry` (SY-03); Mathlib's Schur lemma
`IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`.

**Not covered here.** The finer structure of a block of multiplicity `m > 1`: that, in a basis
adapted to `V_χ ≅ W ⊗ ℂ^m`, the block is `1_{d_χ} ⊗ h_χ` with an `m × m` matrix `h_χ`
(each level of species `χ` is `d_χ`-fold degenerate); explicit point-group character tables or
symmetry-adapted bases for particular molecules; the Wigner–Eckart theorem; continuous groups;
antiunitary symmetries (time reversal).

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Symmetry/HamiltonianBlock.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.
-/
namespace Coelestis.Symmetry

open Module Representation

universe u v

variable {G : Type*} [Group G] [Fintype G]
variable {W : Type v} {V : Type u} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- **SY-04.1 (`H` commutes with the projection operators).** If `H` commutes with every symmetry
operation `ρ(g)`, then `P_χ ∘ H = H ∘ P_χ`, for the character of any representation `σ`. -/
theorem isotypicProjector_comp_hamiltonian (σ : Representation ℂ G W) (ρ : Representation ℂ G V)
    (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) :
    isotypicProjector σ ρ ∘ₗ H = H ∘ₗ isotypicProjector σ ρ := by
  sorry

/-- **SY-04.2 (`H` preserves each isotypic component).** A `G`-invariant `H` maps the
`χ`-isotypic component of `V` into itself: `H` is block diagonal with respect to the isotypic
decomposition. -/
theorem hamiltonian_mem_isotypicComponent [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V)
    (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) {v : V}
    (hv : v ∈ isotypicComponent σ ρ) : H v ∈ isotypicComponent σ ρ := by
  sorry

/-- **SY-04.3 (no matrix elements between different symmetry species).** For non-isomorphic
irreducibles `σ₁ ≇ σ₂`, the off-diagonal block `P_{χ₁} H P_{χ₂}` of a `G`-invariant `H`
vanishes. -/
theorem isotypicProjector_comp_hamiltonian_comp_of_isEmpty_equiv {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₁]
    [FiniteDimensional ℂ W₂] [FiniteDimensional ℂ V] (σ₁ : Representation ℂ G W₁)
    (σ₂ : Representation ℂ G W₂) [σ₁.IsIrreducible] [σ₂.IsIrreducible]
    (hNE : IsEmpty (σ₁.Equiv σ₂)) (ρ : Representation ℂ G V) (H : V →ₗ[ℂ] V)
    (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) :
    isotypicProjector σ₁ ρ ∘ₗ H ∘ₗ isotypicProjector σ₂ ρ = 0 := by
  sorry

/-- **SY-04.4 (block decomposition).** For a complete set of pairwise non-isomorphic irreducibles
`σ i` (as in SY-03.5), a `G`-invariant Hamiltonian is the sum of its diagonal blocks:
`H = ∑_i P_{χ_i} H P_{χ_i}`. -/
theorem hamiltonian_eq_sum_blocks [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (ρ : Representation ℂ G V) (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) :
    H = ∑ i, isotypicProjector (σ i) ρ ∘ₗ H ∘ₗ isotypicProjector (σ i) ρ := by
  sorry

/-- **SY-04.5 (Schur, multiplicity one).** If the `χ`-isotypic component of `V` is itself an
irreducible subrepresentation `S` (for instance when `σ` occurs in `V` exactly once), a
`G`-invariant `H` acts on it as a scalar: `H v = c v` for all `v` in it, so every vector in the
component has the same scalar eigenvalue (a physical energy when `H` is Hermitian). -/
theorem exists_hamiltonian_eq_smul_of_isIrreducible [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V)
    (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) (S : Subrepresentation ρ)
    [S.toRepresentation.IsIrreducible] (hS : S.toSubmodule = isotypicComponent σ ρ) :
    ∃ c : ℂ, ∀ v ∈ isotypicComponent σ ρ, H v = c • v := by
  sorry

/-- **SY-04.6 (eigenspaces are `G`-stable and split by the projectors).** If `H v = E v` for a
`G`-invariant `H`, then `ρ(g) v` and `P_χ v` are eigenvectors (or zero) with the same eigenvalue `E`. -/
theorem hamiltonian_eigen_rho_and_isotypicProjector (σ : Representation ℂ G W)
    (ρ : Representation ℂ G V) (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) {E : ℂ} {v : V}
    (hEig : H v = E • v) :
    (∀ g, H (ρ g v) = E • ρ g v) ∧
      H (isotypicProjector σ ρ v) = E • isotypicProjector σ ρ v := by
  sorry

/-- **SY-04.7 (eigenvectors of definite symmetry).** For a complete set of pairwise
non-isomorphic irreducibles, every eigenvector `v` of a `G`-invariant `H` with eigenvalue `E` is the sum
of its components `P_{χ_i} v`, each lying in the `χ_i`-isotypic component and each an eigenvector
(or zero) with the same eigenvalue `E`. So eigenvectors can always be chosen of definite symmetry. -/
theorem eigenvector_eq_sum_isotypic [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (ρ : Representation ℂ G V) (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) {E : ℂ}
    {v : V} (hEig : H v = E • v) :
    v = ∑ i, isotypicProjector (σ i) ρ v ∧
      ∀ i, isotypicProjector (σ i) ρ v ∈ isotypicComponent (σ i) ρ ∧
        H (isotypicProjector (σ i) ρ v) = E • isotypicProjector (σ i) ρ v := by
  sorry

/-- A representation on a one-dimensional space is irreducible. -/
theorem isIrreducible_of_finrank_eq_one {G U : Type*} [Monoid G] [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ G U) (hRank : finrank ℂ U = 1) : τ.IsIrreducible := by
  sorry

/-- For a swap operator `S`, the linear combination `a·1 + b·S` decomposes into its
symmetric and antisymmetric parts with coefficients `a+b` and `a−b`. The displayed identity
is algebraic, including for complex coefficients. -/
theorem swap_hamiltonian_decomposition {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : E →ₗ[ℂ] E) (a b : ℂ) :
    a • LinearMap.id + b • S =
      (a + b) • ((1 / 2 : ℂ) • (LinearMap.id + S)) +
        (a - b) • ((1 / 2 : ℂ) • (LinearMap.id - S)) := by
  sorry

end Coelestis.Symmetry
