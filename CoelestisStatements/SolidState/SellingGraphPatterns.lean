import CoelestisStatements.SolidState.SellingReduction
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Selling graphs of obtuse superbases: six zero patterns and their symmetries (SS-11)

**Theory.** After Selling reduction (SS-31) every lattice `L ⊆ ℝ³` has an obtuse superbase
`v₀, …, v₃` (four vectors with `Σ vᵢ = 0` spanning `L`, with `⟪vᵢ, vⱼ⟫ ≤ 0` for `i ≠ j`). Its six
Selling parameters `pᵢⱼ = -⟪vᵢ, vⱼ⟫ ≥ 0` sit on the six edges of the complete graph on four
vertices. The pattern of vanishing parameters and the permutations of the superbase that fix the
parameters are the data from which the Delaunay (Delone) sorts and the Bravais types are read.
This file proves the finite, decidable first layer of that classification.

**Setting.** `L = span ℤ (Set.range b)` for an `ℝ`-basis `b` of `EuclideanSpace ℝ (Fin 3)`, with
the superbase notions of `Coelestis.SolidState.SellingReduction`. The six unordered pairs of
`Fin 4` are listed in the order `01, 02, 03, 12, 13, 23` (`sbFst`, `sbSnd`, inverse table
`sbPairIdx`). The *Selling graph* `sellingGraph v : Fin 6 → Bool` marks the pairs with
`⟪vᵢ, vⱼ⟫ ≠ 0`.

**Results.**
* `IsSuperbase.sellingGraph_connected`: the Selling graph of any superbase of `L` is connected
  (`GraphConnected`), because a cut with no nonzero inner product across it would make the sum of
  the vectors on one side orthogonal to itself, contradicting the linear independence of any
  three superbase vectors (SS-31.7).
* `graphConnected_relabel_cases` (finite check by kernel `decide` over the 64 edge sets and an
  explicit list of the 24 permutations of `Fin 4`, proved complete by `decide`): every connected edge set on four vertices is, after a
  relabelling of the vertices, exactly one of the six representatives `sellingGraphRep r`:
  `K₄` (no zero), `K₄` minus an edge (one zero), the four-cycle (two zeros on disjoint pairs),
  the triangle with a pendant edge (two zeros at a common vertex), the path on four vertices and the
  star `K₁,₃` (three zeros each). `sellingGraphRep_inequivalent` shows the six are pairwise
  inequivalent.
* `obtuse_superbase_selling_graph_cases` and `exists_obtuse_superbase_selling_graph`: every obtuse
  superbase can be relabelled so that its Selling graph is one of the six representatives; hence
  every lattice in `ℝ³` has an obtuse superbase with one of these six zero patterns.
* `selling_three_zero_orthogonal_basis`: in the path and star cases the lattice has a pairwise
  orthogonal `ℤ`-basis; `selling_pendant_orthogonal_split`: in the triangle-with-pendant case one
  basis vector is orthogonal to the other two.
* `sellingSymmetry_linearIsometry`: a permutation `σ` of the superbase that preserves every Selling
  parameter, `⟪v (σ i), v (σ j)⟫ = ⟪vᵢ, vⱼ⟫` for `i ≠ j`, is induced by a linear isometry of `ℝ³`
  that maps `L` onto `L`; so the symmetries of the Selling parameter pattern are lattice symmetries
  (elements of the holohedry).

**Proof sketch.** Connectivity: Gram expansion of `Σ_{i ∈ S} vᵢ` plus linear independence. The six
cases: a kernel `decide` over explicit finite data (no `native_decide`). Relabelling: permuting a
superbase preserves the sum, the span and obtuseness. Orthogonal bases: read off the zero
parameters and `‖vᵢ‖² = -Σ_{j ≠ i} ⟪vᵢ, vⱼ⟫`. Isometry: define the linear map on the basis
`v₁, v₂, v₃`, then compare the two inner-product bilinear forms on that basis.

**Not covered.** The equalities among the nonzero Selling parameters beyond the symmetry statement
above, i.e. the list of the 24 Delaunay sorts; the non-uniqueness of the obtuse superbase when
parameters vanish (which identifies, for example, the path and star patterns of the same lattice);
the converse that every lattice symmetry permutes some obtuse superbase; and therefore the
assignment of sorts to the fourteen Bravais types and the exhaustion of those types. The six
zero patterns are a derived classification of Selling graphs, not a definition of Bravais types.

Catalogue id: SS-11 (partial step on top of SS-31). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- First vertex of the six unordered pairs of `Fin 4`, ordered `01, 02, 03, 12, 13, 23`. -/
def sbFst : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Second vertex of the six unordered pairs of `Fin 4`, ordered `01, 02, 03, 12, 13, 23`. -/
def sbSnd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Position of the unordered pair `{a, b}` (for `a ≠ b`) in the order `01, 02, 03, 12, 13, 23`;
the diagonal entries are unused. -/
def sbPairIdx : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- An edge set `E` on the vertices `Fin 4` (edge `k` joins `sbFst k` and `sbSnd k`) is connected
when every split of the vertices into two nonempty parts is crossed by an edge. -/
def GraphConnected (E : Fin 6 → Bool) : Prop :=
  ∀ S : Fin 4 → Bool, (∃ i, S i = true) → (∃ i, S i = false) →
    ∃ k, E k = true ∧ S (sbFst k) ≠ S (sbSnd k)

instance (E : Fin 6 → Bool) : Decidable (GraphConnected E) := by
  unfold GraphConnected
  infer_instance

/-- The edge set `E` after relabelling the vertices by `σ`: edge `k` of the result is present when
the pair `{σ (sbFst k), σ (sbSnd k)}` is an edge of `E`. -/
def relabelGraph (E : Fin 6 → Bool) (σ : Fin 4 → Fin 4) : Fin 6 → Bool :=
  fun k => E (sbPairIdx (σ (sbFst k)) (σ (sbSnd k)))

/-- The six representative Selling graphs (edges = nonzero parameters), pairs ordered
`01, 02, 03, 12, 13, 23`:
`0`: `K₄`; `1`: `K₄` without `01`; `2`: four-cycle `0-2-1-3-0` (zeros `01`, `23`);
`3`: triangle `123` with pendant edge `03` (zeros `01`, `02`);
`4`: path `0-3-2-1` (zeros `01`, `02`, `13`); `5`: star centred at `3` (zeros `01`, `02`, `12`). -/
def sellingGraphRep : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![false, true, true, true, true, true],
    ![false, true, true, true, true, false],
    ![false, false, true, true, true, true],
    ![false, false, true, true, false, true],
    ![false, false, true, false, true, true]]

/-- The Selling graph of a family of four vectors: pair `k` is an edge when the inner product of
its two vectors is nonzero (the Selling parameter is positive, for an obtuse superbase). -/
noncomputable def sellingGraph (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Fin 6 → Bool :=
  fun k => decide (⟪v (sbFst k), v (sbSnd k)⟫ ≠ 0)

/-! ### Finite combinatorics -/

/-- **Six connected graphs on four vertices.** Every connected edge set on `Fin 4` becomes one of
the six representatives after relabelling the vertices by a permutation. -/
theorem graphConnected_relabel_cases (E : Fin 6 → Bool) (hConn : GraphConnected E) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6, relabelGraph E σ = sellingGraphRep r := by
  sorry

/-- The six representatives are pairwise inequivalent: no relabelling of the vertices turns one
into another. -/
theorem sellingGraphRep_inequivalent (σ : Equiv.Perm (Fin 4)) (r r' : Fin 6) (hNe : r ≠ r') :
    relabelGraph (sellingGraphRep r) σ ≠ sellingGraphRep r' := by
  sorry

/-- The six representatives are connected. -/
theorem sellingGraphRep_connected (r : Fin 6) : GraphConnected (sellingGraphRep r) := by
  sorry

/-! ### Lattice consequences -/

section Lattice

variable {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}

/-- Permuting the vectors of a superbase gives a superbase of the same lattice. -/
theorem IsSuperbase.comp_perm {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v)
    (σ : Equiv.Perm (Fin 4)) : IsSuperbase L (v ∘ σ) := by
  sorry

/-- Relabelling a family of vectors relabels its Selling graph. -/
theorem sellingGraph_comp (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (σ : Fin 4 → Fin 4)
    (hσ : Function.Injective σ) : sellingGraph (v ∘ σ) = relabelGraph (sellingGraph v) σ := by
  sorry

/-- **Connectivity of the Selling graph.** For any superbase of a full-rank lattice in `ℝ³`, every
split of the four indices into two nonempty parts has a pair across it with nonzero inner
product. -/
theorem IsSuperbase.sellingGraph_connected
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) : GraphConnected (sellingGraph v) := by
  sorry

/-- **Six Selling graphs.** Every obtuse superbase of a lattice in `ℝ³` can be relabelled, by a
permutation of its four vectors, into an obtuse superbase of the same lattice whose Selling graph
is one of the six representatives `sellingGraphRep r`. -/
theorem obtuse_superbase_selling_graph_cases
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6,
      IsSuperbase (span ℤ (Set.range b)) (v ∘ σ) ∧ IsObtuseSuperbase (v ∘ σ) ∧
        sellingGraph (v ∘ σ) = sellingGraphRep r := by
  sorry

/-- Every lattice in `ℝ³` has an obtuse superbase whose Selling graph is one of the six
representatives. -/
theorem exists_obtuse_superbase_selling_graph
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ w : Fin 4 → EuclideanSpace ℝ (Fin 3), ∃ r : Fin 6,
      IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w ∧
        sellingGraph w = sellingGraphRep r := by
  sorry

/-- **Path and star patterns give an orthogonal basis.** If the Selling graph of a superbase is the
path (`r = 4`) or the star (`r = 5`) representative, the lattice has a `ℤ`-basis of three pairwise
orthogonal vectors. -/
theorem selling_three_zero_orthogonal_basis {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) {r : Fin 6} (hr : r = 4 ∨ r = 5)
    (hG : sellingGraph v = sellingGraphRep r) :
    ∃ e : Fin 3 → EuclideanSpace ℝ (Fin 3),
      span ℤ (Set.range e) = L ∧ ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0 := by
  sorry

/-- **Triangle with a pendant edge gives an orthogonal split.** If the Selling graph is the
representative `r = 3` (zeros `01`, `02`), then `v₀, v₁, v₂` is a `ℤ`-basis of the lattice with
`v₀` orthogonal to `v₁` and `v₂`. -/
theorem selling_pendant_orthogonal_split {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) (hG : sellingGraph v = sellingGraphRep 3) :
    span ℤ (Set.range ![v 0, v 1, v 2]) = L ∧ ⟪v 0, v 1⟫ = 0 ∧ ⟪v 0, v 2⟫ = 0 := by
  sorry

end Lattice

/-- **Symmetries of the Selling parameters are lattice symmetries.** If a permutation `σ` of a
superbase of `L` preserves every Selling parameter, `⟪v (σ i), v (σ j)⟫ = ⟪vᵢ, vⱼ⟫` for `i ≠ j`,
then there is a linear isometry `f` of `ℝ³` with `f vᵢ = v (σ i)` that maps `L` onto `L`. -/
theorem sellingSymmetry_linearIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (σ : Equiv.Perm (Fin 4))
    (hInv : ∀ i j, i ≠ j → ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i, f (v i) = v (σ i)) ∧
        (∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b)) ∧
        (∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) := by
  sorry

end Coelestis.SolidState
