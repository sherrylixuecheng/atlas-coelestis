import Coelestis.Symmetry.IsotypicProjector
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Tactic.Module

/-!
# SY-04 · Symmetry-adapted block diagonalization of the Hamiltonian

**Theory (Wigner 1931).** A Hamiltonian `H` on a finite-dimensional complex space `V` that commutes
with every symmetry operation `ρ(g)` of a finite group `G` commutes with every character projection
operator `P_χ` (SY-03), so it maps each isotypic component into itself and, for a complete set of
irreducibles, `H = ∑_χ P_χ H P_χ`: there are no matrix elements between different symmetry species.
If an isotypic component is itself irreducible (multiplicity one), Schur's lemma makes `H` a scalar
on it, and eigenvectors of `H` split into eigenvectors of definite symmetry. Setting, assumptions
and what is not covered: see the statement file
`CoelestisStatements/Symmetry/HamiltonianBlock.lean`.

**Proof sketch.**
* `P_χ` is a linear combination of the `ρ(g)`, each of which commutes with `H`.
* Hence `H (P_χ w) = P_χ (H w)` lies in `range P_χ`, the isotypic component (SY-03.8).
* Off-diagonal blocks: `P_{χ₁} H P_{χ₂} = H P_{χ₁} P_{χ₂} = 0` (SY-03.4); block sum:
  `∑ P_χ H P_χ = ∑ H P_χ P_χ = H ∑ P_χ = H` (SY-03.3, SY-03.5).
* Multiplicity one: the restriction of `H` to the irreducible isotypic component is an intertwiner,
  hence a scalar by Schur's lemma over the algebraically closed field `ℂ`.
* Eigenvectors: `H (P_χ v) = P_χ (H v) = E P_χ v`, and `v = ∑ P_χ v`.

Catalogue: SY-04 (propositions SY-04.1–SY-04.7).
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
  ext v
  simp only [isotypicProjector, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← LinearMap.comp_apply H (ρ g), hInv g, LinearMap.comp_apply]

/-- **SY-04.2 (`H` preserves each isotypic component).** A `G`-invariant `H` maps the
`χ`-isotypic component of `V` into itself: `H` is block diagonal with respect to the isotypic
decomposition. -/
theorem hamiltonian_mem_isotypicComponent [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V)
    (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) {v : V}
    (hv : v ∈ isotypicComponent σ ρ) : H v ∈ isotypicComponent σ ρ := by
  rw [← range_isotypicProjector] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨H w, ?_⟩
  rw [← LinearMap.comp_apply, isotypicProjector_comp_hamiltonian σ ρ H hInv, LinearMap.comp_apply]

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
  rw [← LinearMap.comp_assoc, isotypicProjector_comp_hamiltonian σ₁ ρ H hInv,
    LinearMap.comp_assoc, isotypicProjector_comp_of_isEmpty_equiv σ₁ σ₂ hNE ρ,
    LinearMap.comp_zero]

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
  have hblock : ∀ i, isotypicProjector (σ i) ρ ∘ₗ H ∘ₗ isotypicProjector (σ i) ρ =
      H ∘ₗ isotypicProjector (σ i) ρ := fun i => by
    rw [← LinearMap.comp_assoc, isotypicProjector_comp_hamiltonian (σ i) ρ H hInv,
      LinearMap.comp_assoc, isotypicProjector_comp_self]
  simp only [hblock]
  ext v
  have := congrArg H (LinearMap.congr_fun (sum_isotypicProjector σ hDistinct hComplete ρ) v)
  simp only [LinearMap.sum_apply, LinearMap.id_apply, map_sum] at this
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, this]

/-- **SY-04.5 (Schur, multiplicity one).** If the `χ`-isotypic component of `V` is itself an
irreducible subrepresentation `S` (for instance when `σ` occurs in `V` exactly once), a
`G`-invariant `H` acts on it as a scalar: `H v = c v` for all `v` in it, so every vector in the
component has the same scalar eigenvalue (a physical energy when `H` is Hermitian). -/
theorem exists_hamiltonian_eq_smul_of_isIrreducible [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G W) [σ.IsIrreducible] (ρ : Representation ℂ G V)
    (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) (S : Subrepresentation ρ)
    [S.toRepresentation.IsIrreducible] (hS : S.toSubmodule = isotypicComponent σ ρ) :
    ∃ c : ℂ, ∀ v ∈ isotypicComponent σ ρ, H v = c • v := by
  have hmaps : ∀ x : S.toSubmodule, H (x : V) ∈ S.toSubmodule := fun x => by
    have hx : (x : V) ∈ isotypicComponent σ ρ := by rw [← hS]; exact x.2
    have := hamiltonian_mem_isotypicComponent σ ρ H hInv hx
    rwa [← hS] at this
  let Hs : S.toSubmodule →ₗ[ℂ] S.toSubmodule :=
    { toFun := fun x => ⟨H (x : V), hmaps x⟩
      map_add' := fun x y => Subtype.ext (map_add H (x : V) y)
      map_smul' := fun c x => Subtype.ext (map_smul H c (x : V)) }
  let f : IntertwiningMap S.toRepresentation S.toRepresentation :=
    Hs.intertwiningMap_of_isIntertwiningMap _ _ fun g x => Subtype.ext <| by
      change H (ρ g x) = ρ g (H x)
      rw [← LinearMap.comp_apply, hInv g, LinearMap.comp_apply]
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := S.toRepresentation)).2 f
  refine ⟨c, fun v hv => ?_⟩
  rw [← hS] at hv
  have := congrArg (fun φ : IntertwiningMap S.toRepresentation S.toRepresentation =>
    (φ ⟨v, hv⟩ : V)) hc
  simpa [f, Hs] using this.symm

/-- **SY-04.6 (eigenspaces are `G`-stable and split by the projectors).** If `H v = E v` for a
`G`-invariant `H`, then `ρ(g) v` and `P_χ v` are eigenvectors (or zero) with the same eigenvalue `E`. -/
theorem hamiltonian_eigen_rho_and_isotypicProjector (σ : Representation ℂ G W)
    (ρ : Representation ℂ G V) (H : V →ₗ[ℂ] V) (hInv : ∀ g, H ∘ₗ ρ g = ρ g ∘ₗ H) {E : ℂ} {v : V}
    (hEig : H v = E • v) :
    (∀ g, H (ρ g v) = E • ρ g v) ∧
      H (isotypicProjector σ ρ v) = E • isotypicProjector σ ρ v := by
  refine ⟨fun g => ?_, ?_⟩
  · rw [← LinearMap.comp_apply, hInv g, LinearMap.comp_apply, hEig, map_smul]
  · rw [← LinearMap.comp_apply, ← isotypicProjector_comp_hamiltonian σ ρ H hInv,
      LinearMap.comp_apply, hEig, map_smul]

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
  refine ⟨?_, fun i => ⟨?_, (hamiltonian_eigen_rho_and_isotypicProjector (σ i) ρ H hInv hEig).2⟩⟩
  · have := LinearMap.congr_fun (sum_isotypicProjector σ hDistinct hComplete ρ) v
    rw [LinearMap.sum_apply, LinearMap.id_apply] at this
    exact this.symm
  · rw [← range_isotypicProjector]
    exact LinearMap.mem_range_self _ v

/-- A representation on a one-dimensional space is irreducible. -/
theorem isIrreducible_of_finrank_eq_one {G U : Type*} [Monoid G] [AddCommGroup U] [Module ℂ U]
    (τ : Representation ℂ G U) (hRank : finrank ℂ U = 1) : τ.IsIrreducible := by
  have : IsSimpleModule ℂ U := isSimpleModule_iff_finrank_eq_one.mpr hRank
  have : Nontrivial U := Module.nontrivial_of_finrank_eq_succ hRank
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun T => ?_ }
  · obtain ⟨x, hx⟩ := exists_ne (0 : U)
    have : x ∈ (⊤ : Subrepresentation τ) := trivial
    rw [← h] at this
    exact hx (this : x ∈ (⊥ : Submodule ℂ U))
  · rcases eq_bot_or_eq_top T.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- For a swap operator `S`, the linear combination `a·1 + b·S` decomposes into its
symmetric and antisymmetric parts with coefficients `a+b` and `a−b`. The displayed identity
is algebraic, including for complex coefficients. -/
theorem swap_hamiltonian_decomposition {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : E →ₗ[ℂ] E) (a b : ℂ) :
    a • LinearMap.id + b • S =
      (a + b) • ((1 / 2 : ℂ) • (LinearMap.id + S)) +
        (a - b) • ((1 / 2 : ℂ) • (LinearMap.id - S)) := by
  module

end Coelestis.Symmetry
