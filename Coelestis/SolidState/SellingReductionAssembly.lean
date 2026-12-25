import Coelestis.SolidState.SellingParamInvariant
import Coelestis.SolidState.SellingHolohedryCount

/-!
# Selling (Delone) reduction and lattice holohedry in three dimensions: assembly (SS-11)

Theory. The fourteen Bravais lattices fall into seven lattice systems (Bravais 1850). Selling (1874)
and Delone (1933) classify three-dimensional lattices through obtuse superbases: four lattice vectors
`v₀ + v₁ + v₂ + v₃ = 0` spanning `L` over `ℤ`, with all six Selling parameters `−⟪vᵢ, vⱼ⟫ ≥ 0`.

This module re-exposes, under one module, the results proved in `SellingGraphPatterns` (Selling
graphs and their six connected patterns), `SellingObtuseUniqueness` (Gram identity in Selling
coordinates, uniqueness of the obtuse superbase when all parameters are positive),
`SellingDeloneMoves` (Delone moves at vanishing parameters, the uniqueness criterion),
`SellingDeloneClosure` (the obtuse superbases are exactly one Delone class), `SellingParamInvariant`
(the multiset of Selling parameters is a lattice invariant), `SellingHolohedry` (the holohedry
through the table of obtuse superbases) and `SellingHolohedryCount` (its order is 2, 4, 8, 12, 16,
24 or 48). Each theorem below is a wrapper with the hypotheses of the original intact. They build
on Selling reduction, SS-31.

Setting and inputs: lattices `L = span_ℤ(b₀, b₁, b₂)` in `EuclideanSpace ℝ (Fin 3)` for any real
basis `b`; the holohedry is the group of linear isometries of `ℝ³` mapping `L` onto `L`.

Not covered: the fourteen Bravais types (arithmetic classes, `GL(3, ℤ)` conjugacy of the
holohedries); identification of the holohedry with a named point group. `sa_existsUnique_latticeSystem`
labels the lattice system by the holohedry order only (labelled version; the point group is not
identified); the substantive result is `sa_card_latticeIsometry_mem`.

Catalogue id: SS-11. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

section Lattice

variable {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}

/-- SS-11.4. **Connectivity of the Selling graph.** For any superbase of a full-rank lattice in
`ℝ³`, every split of the four indices into two nonempty parts has a pair across it with nonzero
inner product. Wrapper of `IsSuperbase.sellingGraph_connected` (`SellingGraphPatterns`). -/
theorem sa_IsSuperbase_sellingGraph_connected
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) : GraphConnected (sellingGraph v) :=
  IsSuperbase.sellingGraph_connected b hv

/-- SS-11.5. **Six connected graphs on four vertices.** Every connected edge set on `Fin 4`
becomes one of the six representatives after relabelling the vertices by a permutation. Wrapper of
`graphConnected_relabel_cases` (`SellingGraphPatterns`). -/
theorem sa_graphConnected_relabel_cases (E : Fin 6 → Bool) (hConn : GraphConnected E) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6, relabelGraph E σ = sellingGraphRep r :=
  graphConnected_relabel_cases E hConn

/-- SS-11.6. The six representatives are pairwise inequivalent: no relabelling of the vertices
turns one into another. Wrapper of `sellingGraphRep_inequivalent` (`SellingGraphPatterns`). -/
theorem sa_sellingGraphRep_inequivalent (σ : Equiv.Perm (Fin 4)) (r r' : Fin 6) (hNe : r ≠ r') :
    relabelGraph (sellingGraphRep r) σ ≠ sellingGraphRep r' :=
  sellingGraphRep_inequivalent σ r r' hNe

/-- SS-11.7. The six representatives are connected. Wrapper of `sellingGraphRep_connected`
(`SellingGraphPatterns`). -/
theorem sa_sellingGraphRep_connected (r : Fin 6) : GraphConnected (sellingGraphRep r) :=
  sellingGraphRep_connected r

/-- SS-11.8. Permuting the vectors of a superbase gives a superbase of the same lattice. Wrapper
of `IsSuperbase.comp_perm` (`SellingGraphPatterns`). -/
theorem sa_IsSuperbase_comp_perm {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v)
    (σ : Equiv.Perm (Fin 4)) : IsSuperbase L (v ∘ σ) :=
  IsSuperbase.comp_perm hv σ

/-- SS-11.9. Relabelling a family of vectors relabels its Selling graph. Wrapper of
`sellingGraph_comp` (`SellingGraphPatterns`). -/
theorem sa_sellingGraph_comp (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (σ : Fin 4 → Fin 4)
    (hσ : Function.Injective σ) : sellingGraph (v ∘ σ) = relabelGraph (sellingGraph v) σ :=
  sellingGraph_comp v σ hσ

/-- SS-11.10. **Six Selling graphs.** Every obtuse superbase of a lattice in `ℝ³` can be
relabelled, by a permutation of its four vectors, into an obtuse superbase of the same lattice
whose Selling graph is one of the six representatives `sellingGraphRep r`. Wrapper of
`obtuse_superbase_selling_graph_cases` (`SellingGraphPatterns`). -/
theorem sa_obtuse_superbase_selling_graph_cases
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6,
      IsSuperbase (span ℤ (Set.range b)) (v ∘ σ) ∧ IsObtuseSuperbase (v ∘ σ) ∧
        sellingGraph (v ∘ σ) = sellingGraphRep r :=
  obtuse_superbase_selling_graph_cases b hv hObt

/-- SS-11.11. Every lattice in `ℝ³` has an obtuse superbase whose Selling graph is one of the six
representatives. Wrapper of `exists_obtuse_superbase_selling_graph` (`SellingGraphPatterns`). -/
theorem sa_exists_obtuse_superbase_selling_graph
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ w : Fin 4 → EuclideanSpace ℝ (Fin 3), ∃ r : Fin 6,
      IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w ∧
        sellingGraph w = sellingGraphRep r :=
  exists_obtuse_superbase_selling_graph b

/-- SS-11.12. **Path and star patterns give an orthogonal basis.** If the Selling graph of a
superbase is the path (`r = 4`) or the star (`r = 5`) representative, the lattice has a `ℤ`-basis
of three pairwise orthogonal vectors. Wrapper of `selling_three_zero_orthogonal_basis`
(`SellingGraphPatterns`). -/
theorem sa_selling_three_zero_orthogonal_basis {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) {r : Fin 6} (hr : r = 4 ∨ r = 5)
    (hG : sellingGraph v = sellingGraphRep r) :
    ∃ e : Fin 3 → EuclideanSpace ℝ (Fin 3),
      span ℤ (Set.range e) = L ∧ ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0 :=
  selling_three_zero_orthogonal_basis hv hr hG

/-- SS-11.13. **Triangle with a pendant edge gives an orthogonal split.** If the Selling graph is
the representative `r = 3` (zeros `01`, `02`), then `v₀, v₁, v₂` is a `ℤ`-basis of the lattice
with `v₀` orthogonal to `v₁` and `v₂`. Wrapper of `selling_pendant_orthogonal_split`
(`SellingGraphPatterns`). -/
theorem sa_selling_pendant_orthogonal_split {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) (hG : sellingGraph v = sellingGraphRep 3) :
    span ℤ (Set.range ![v 0, v 1, v 2]) = L ∧ ⟪v 0, v 1⟫ = 0 ∧ ⟪v 0, v 2⟫ = 0 :=
  selling_pendant_orthogonal_split hv hG

/-- SS-11.14. **Symmetries of the Selling parameters are lattice symmetries.** If a permutation
`σ` of a superbase of `L` preserves every Selling parameter, `⟪v (σ i), v (σ j)⟫ = ⟪vᵢ, vⱼ⟫` for
`i ≠ j`, then there is a linear isometry `f` of `ℝ³` with `f vᵢ = v (σ i)` that maps `L` onto `L`.
Wrapper of `sellingSymmetry_linearIsometry` (`SellingGraphPatterns`). -/
theorem sa_sellingSymmetry_linearIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (σ : Equiv.Perm (Fin 4))
    (hInv : ∀ i j, i ≠ j → ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i, f (v i) = v (σ i)) ∧
        (∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b)) ∧
        (∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :=
  sellingSymmetry_linearIsometry b hv σ hInv

/-- SS-11.15.  Wrapper of `inner_sellingComb` (`SellingObtuseUniqueness`). -/
theorem sa_inner_sellingComb {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (x y : Fin 4 → ℤ) :
    ⟪sellingComb v x, sellingComb v y⟫ =
      ∑ m, sellingParam v m * ((coordDiff x m : ℝ) * (coordDiff y m : ℝ)) :=
  inner_sellingComb hSum x y

/-- SS-11.16.  Wrapper of `sellingParam_nonneg` (`SellingObtuseUniqueness`). -/
theorem sa_sellingParam_nonneg {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hObt : IsObtuseSuperbase v)
    (m : Fin 6) : 0 ≤ sellingParam v m :=
  sellingParam_nonneg hObt m

/-- SS-11.17. **Parity comparison.** For an obtuse superbase, a lattice vector is at least as long
as any vector whose Selling coordinates have the same parity differences and differences in `{0,
±1}`. Wrapper of `sellingComb_parity_le` (`SellingObtuseUniqueness`). -/
theorem sa_sellingComb_parity_le {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (hObt : IsObtuseSuperbase v) (x z : Fin 4 → ℤ)
    (hPar : ∀ m, 2 ∣ coordDiff x m - coordDiff z m) (hz : ∀ m, coordDiff z m ^ 2 ≤ 1) :
    ⟪sellingComb v z, sellingComb v z⟫ ≤ ⟪sellingComb v x, sellingComb v x⟫ :=
  sellingComb_parity_le hSum hObt x z hPar hz

/-- SS-11.18. **All obtuse superbases relative to one.** If `v` and `w` are obtuse superbases of
the same lattice, each `w k` has Selling coordinates `y` in `v` with `y 0 = 0` whose difference
across every pair with nonzero Selling parameter of `v` is `0` or `±1`. Wrapper of
`obtuse_superbase_coord_step` (`SellingObtuseUniqueness`). -/
theorem sa_obtuse_superbase_coord_step
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (k : Fin 4) :
    ∃ y : Fin 4 → ℤ, w k = sellingComb v y ∧ y 0 = 0 ∧
      ∀ m, sellingParam v m ≠ 0 → coordDiff y m ^ 2 ≤ 1 :=
  obtuse_superbase_coord_step b hv hObt hw hwObt k

/-- SS-11.19. **Uniqueness of the obtuse superbase when all six Selling parameters are positive.**
If `v` is an obtuse superbase of `L` with `⟪vᵢ, vⱼ⟫ < 0` for all `i ≠ j`, every obtuse superbase
`w` of `L` is `v ∘ σ` or `-(v ∘ σ)` for a permutation `σ`. Wrapper of
`obtuse_superbase_unique_of_neg` (`SellingObtuseUniqueness`). -/
theorem sa_obtuse_superbase_unique_of_neg
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hNeg : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 0)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    ∃ σ : Equiv.Perm (Fin 4), w = v ∘ σ ∨ w = -(v ∘ σ) :=
  obtuse_superbase_unique_of_neg b hv hObt hNeg hw hwObt

/-- SS-11.20. A linear isometry mapping the lattice onto itself maps obtuse superbases to obtuse
superbases. Wrapper of `IsSuperbase.map_isometry` (`SellingObtuseUniqueness`). -/
theorem sa_IsSuperbase_map_isometry {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ L, f x ∈ L) (hOnto : ∀ y ∈ L, ∃ x ∈ L, f x = y) :
    IsSuperbase L (f ∘ v) ∧ IsObtuseSuperbase (f ∘ v) :=
  IsSuperbase.map_isometry hv hObt f hInto hOnto

/-- SS-11.21. **Holohedry of a lattice with six positive Selling parameters.** Every linear
isometry mapping the lattice onto itself acts on the obtuse superbase as `± σ`, where the
permutation `σ` preserves every Selling parameter. Wrapper of `lattice_isometry_eq_signed_perm`
(`SellingObtuseUniqueness`). -/
theorem sa_lattice_isometry_eq_signed_perm
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hNeg : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 0)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b))
    (hOnto : ∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ i, f (v i) = s • v (σ i)) ∧
      ∀ i j, i ≠ j → ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫ :=
  lattice_isometry_eq_signed_perm b hv hObt hNeg f hInto hOnto

/-- SS-11.22. **Selling parameters after a Selling move.** For the move at `(i, j)` and the other
two indices `p`, `q`, the new inner products are `-⟪vᵢ, vⱼ⟫`, `⟪vᵢ, vⱼ⟫ + ⟪vᵢ, v_q⟫`, `⟪vⱼ, v_p⟫ +
⟪vⱼ, vᵢ⟫` and `⟪v_p, v_q⟫ - ⟪vᵢ, vⱼ⟫`. Wrapper of `inner_sellingMove_cases`
(`SellingDeloneMoves`). -/
theorem sa_inner_sellingMove_cases {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    {i j p q : Fin 4} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    (hpq : p ≠ q) :
    ⟪sellingMove v i j i, sellingMove v i j j⟫ = -⟪v i, v j⟫ ∧
      ⟪sellingMove v i j i, sellingMove v i j p⟫ = ⟪v i, v j⟫ + ⟪v i, v q⟫ ∧
      ⟪sellingMove v i j j, sellingMove v i j p⟫ = ⟪v j, v p⟫ + ⟪v j, v i⟫ ∧
      ⟪sellingMove v i j p, sellingMove v i j q⟫ = ⟪v p, v q⟫ - ⟪v i, v j⟫ :=
  inner_sellingMove_cases hSum hij hpi hpj hqi hqj hpq

/-- SS-11.23. **Delone move at a vanishing Selling parameter.** If `v` is an obtuse superbase with
`⟪vᵢ, vⱼ⟫ = 0`, the Selling move at `(i, j)` gives another obtuse superbase. Wrapper of
`IsObtuseSuperbase.sellingMove_of_inner_eq_zero` (`SellingDeloneMoves`). -/
theorem sa_IsObtuseSuperbase_sellingMove_of_inner_eq_zero {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ k, v k = 0) (hObt : IsObtuseSuperbase v) {i j : Fin 4} (hij : i ≠ j)
    (hZero : ⟪v i, v j⟫ = 0) : IsObtuseSuperbase (sellingMove v i j) :=
  IsObtuseSuperbase.sellingMove_of_inner_eq_zero hSum hObt hij hZero

/-- SS-11.24. **Non-uniqueness at a vanishing parameter.** If `⟪vᵢ, vⱼ⟫ = 0` for an obtuse
superbase `v` of `L`, the Selling move at `(i, j)` is an obtuse superbase of `L` that is not `v ∘
σ` or `-(v ∘ σ)` for any permutation `σ`. Wrapper of
`obtuse_superbase_not_unique_of_inner_eq_zero` (`SellingDeloneMoves`). -/
theorem sa_obtuse_superbase_not_unique_of_inner_eq_zero
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) {i j : Fin 4}
    (hij : i ≠ j) (hZero : ⟪v i, v j⟫ = 0) :
    IsSuperbase (span ℤ (Set.range b)) (sellingMove v i j) ∧
      IsObtuseSuperbase (sellingMove v i j) ∧
      ∀ σ : Equiv.Perm (Fin 4), sellingMove v i j ≠ v ∘ σ ∧ sellingMove v i j ≠ -(v ∘ σ) :=
  obtuse_superbase_not_unique_of_inner_eq_zero b hv hObt hij hZero

/-- SS-11.25. **Uniqueness criterion.** An obtuse superbase of a lattice in `ℝ³` is unique up to
permutation and global sign if and only if all six of its Selling parameters are nonzero. Wrapper
of `obtuse_superbase_unique_iff` (`SellingDeloneMoves`). -/
theorem sa_obtuse_superbase_unique_iff
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    (∀ w, IsSuperbase (span ℤ (Set.range b)) w → IsObtuseSuperbase w →
        ∃ σ : Equiv.Perm (Fin 4), w = v ∘ σ ∨ w = -(v ∘ σ)) ↔
      ∀ i j, i ≠ j → ⟪v i, v j⟫ ≠ 0 :=
  obtuse_superbase_unique_iff b hv hObt

/-- SS-11.26. **Delone moves keep obtuse superbases.** Every member of the Delone class of an
obtuse superbase of `L` is an obtuse superbase of `L`. Wrapper of
`DeloneReach.isSuperbase_isObtuse` (`SellingDeloneClosure`). -/
theorem sa_DeloneReach_isSuperbase_isObtuse {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (h : DeloneReach v w) : IsSuperbase L w ∧ IsObtuseSuperbase w :=
  DeloneReach.isSuperbase_isObtuse hv hObt h

/-- SS-11.27. **Class minima.** Let `v` and `w` be obtuse superbases of the same lattice and let
`e` be `w`-coordinates with all differences in `{0, ±1}` (for example a `0/1` vector, i.e. a sum
of some `w k`). Then every `v`-coordinate vector `y` of the same lattice vector has differences
`0` or `±1` across every pair with nonzero Selling parameter of `v`. Wrapper of
`coordDiff_sq_le_of_sellingComb_eq` (`SellingDeloneClosure`). -/
theorem sa_coordDiff_sq_le_of_sellingComb_eq {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase L w) (hwObt : IsObtuseSuperbase w) (y e : Fin 4 → ℤ)
    (he : ∀ m, coordDiff e m ^ 2 ≤ 1) (hEq : sellingComb v y = sellingComb w e) (m : Fin 6)
    (hm : sellingParam v m ≠ 0) : coordDiff y m ^ 2 ≤ 1 :=
  coordDiff_sq_le_of_sellingComb_eq hv hObt hw hwObt y e he hEq m hm

/-- SS-11.28. **Seven distinct classes modulo `2L`.** For a superbase `w` of a full lattice `L`
and a nonconstant `0/1` coordinate vector `e`, the sum `sellingComb w e` of the selected vectors
is not twice a lattice vector. Wrapper of `sellingComb_not_mem_two_smul` (`SellingDeloneClosure`).
-/
theorem sa_sellingComb_not_mem_two_smul (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (e : Fin 4 → ℤ) (hBool : ∀ i, e i = 0 ∨ e i = 1) (hNonconst : ∃ i j, e i ≠ e j) :
    ¬ ∃ x ∈ span ℤ (Set.range b), sellingComb w e = (2 : ℝ) • x :=
  sellingComb_not_mem_two_smul b hw e hBool hNonconst

/-- SS-11.29. **Every obtuse superbase arises by Delone moves.** If `v` and `w` are obtuse
superbases of the same lattice in `ℝ³`, then `w` is obtained from `v` by finitely many Delone
moves (Selling moves at pairs with vanishing Selling parameter), permutations and sign changes.
Wrapper of `obtuse_superbase_deloneReach` (`SellingDeloneClosure`). -/
theorem sa_obtuse_superbase_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    DeloneReach v w :=
  obtuse_superbase_deloneReach b hv hObt hw hwObt

/-- SS-11.30. **The obtuse superbases of a lattice form one Delone class.** For an obtuse
superbase `v` of `L`, a family `w` is an obtuse superbase of `L` if and only if it is reachable
from `v` by Delone moves, permutations and sign changes. Wrapper of
`obtuse_superbase_iff_deloneReach` (`SellingDeloneClosure`). -/
theorem sa_obtuse_superbase_iff_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    (IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w) ↔ DeloneReach v w :=
  obtuse_superbase_iff_deloneReach b hv hObt

/-- SS-11.31. **Lattice isometries act within the Delone class.** Every linear isometry of `ℝ³`
that maps the lattice onto itself carries an obtuse superbase `v` to a member of the Delone class
of `v`. Wrapper of `lattice_isometry_deloneReach` (`SellingDeloneClosure`). -/
theorem sa_lattice_isometry_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b))
    (hOnto : ∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :
    DeloneReach v (f ∘ v) :=
  lattice_isometry_deloneReach b hv hObt f hInto hOnto

/-- SS-11.32. **The Selling parameters are a lattice invariant (as a multiset).** Any two obtuse
superbases of the same lattice in `ℝ³` have the same multiset of six Selling parameters. Wrapper
of `sellingParam_multiset_eq` (`SellingParamInvariant`). -/
theorem sa_sellingParam_multiset_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    Finset.univ.val.map (sellingParam w) = Finset.univ.val.map (sellingParam v) :=
  sellingParam_multiset_eq b hv hObt hw hwObt

/-- SS-11.33. **The number of vanishing Selling parameters is a lattice invariant.** Wrapper of
`card_sellingParam_eq_zero_eq` (`SellingParamInvariant`). -/
theorem sa_card_sellingParam_eq_zero_eq
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    (Finset.univ.filter fun m => sellingParam w m = 0).card =
      (Finset.univ.filter fun m => sellingParam v m = 0).card :=
  card_sellingParam_eq_zero_eq b hv hObt hw hwObt

/-- SS-11.34. **The obtuse superbases of a lattice, listed.** If `v` is an obtuse superbase of `L`
whose Selling graph is the representative graph `r`, every obtuse superbase `w` of `L` is, up to a
permutation `σ` and the global sign, one of the families listed in `superbaseTable r`. Wrapper of
`obtuse_superbase_mem_superbaseTable` (`SellingDeloneClosure`). -/
theorem sa_obtuse_superbase_mem_superbaseTable
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    ∃ x ∈ superbaseTable r, ∃ σ : Equiv.Perm (Fin 4),
      w = (fun k => sellingComb v (x (σ k))) ∨ w = -(fun k => sellingComb v (x (σ k))) :=
  obtuse_superbase_mem_superbaseTable b hv hObt hw hwObt r hr

/-- SS-11.35. **Every listed family is an obtuse superbase.** Conversely, for `v` as above each
entry of `superbaseTable r` gives an obtuse superbase of `L`. Wrapper of `superbaseTable_isObtuse`
(`SellingDeloneClosure`). -/
theorem sa_superbaseTable_isObtuse {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (r : Fin 6) (hr : sellingGraph v = sellingGraphRep r) :
    ∀ x ∈ superbaseTable r,
      IsSuperbase L (fun k => sellingComb v (x k)) ∧
        IsObtuseSuperbase (fun k => sellingComb v (x k)) :=
  superbaseTable_isObtuse hv hObt r hr

/-- SS-11.36. **Superbases with equal Selling parameters are related by a lattice isometry.** If
`v` and `w` are superbases of `L` with `⟪wᵢ, wⱼ⟫ = ⟪vᵢ, vⱼ⟫` for `i ≠ j`, there is a linear
isometry `f` of `ℝ³` with `f vᵢ = wᵢ` that maps `L` onto `L`. Wrapper of
`superbase_gram_linearIsometry` (`SellingHolohedry`). -/
theorem sa_superbase_gram_linearIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (hGramOff : ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i, f (v i) = w i) ∧
        (∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b)) ∧
        (∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :=
  superbase_gram_linearIsometry b hv hw hGramOff

/-- SS-11.37. **The holohedry acts simply transitively on Gram-equal superbases.** For a superbase
`v` of `L` and every superbase `w` of `L` with the same off-diagonal inner products, exactly one
lattice isometry `f` satisfies `f ∘ v = w`. Wrapper of `existsUnique_latticeIsometry`
(`SellingHolohedry`). -/
theorem sa_existsUnique_latticeIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (hGram : ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫) :
    ∃! f : LatticeIsometry (span ℤ (Set.range b)), f.1 ∘ v = w :=
  existsUnique_latticeIsometry b hv hw hGram

/-- SS-11.37. **Order of the holohedry.** The number of lattice isometries equals the number of
superbases of `L` with the same off-diagonal inner products as a fixed superbase `v`. Wrapper of
`card_latticeIsometry` (`SellingHolohedry`). -/
theorem sa_card_latticeIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) =
      Nat.card (GramSuperbase (span ℤ (Set.range b)) v) :=
  card_latticeIsometry b hv

/-- SS-11.38. **The holohedry through the table.** Let `v` be an obtuse superbase of `L` whose
Selling graph is the representative graph `r`. A family `w` is `f ∘ v` for a lattice isometry `f`
if and only if `w = ± (k ↦ Σᵢ x (σ k) i • vᵢ)` for an entry `x` of `superbaseTable r` and a
permutation `σ` such that `w` has the same off-diagonal inner products as `v`. Wrapper of
`latticeIsometry_iff_table` (`SellingHolohedry`). -/
theorem sa_latticeIsometry_iff_table
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    (∃ f : LatticeIsometry (span ℤ (Set.range b)), w = f.1 ∘ v) ↔
      (∃ x ∈ superbaseTable r, ∃ σ : Equiv.Perm (Fin 4),
        (w = (fun k => sellingComb v (x (σ k))) ∨ w = -(fun k => sellingComb v (x (σ k))))) ∧
        ∀ i j, i ≠ j → ⟪w i, w j⟫ = ⟪v i, v j⟫ :=
  latticeIsometry_iff_table b hv hObt r hr

/-- SS-11.39. **The pairs of the table are distinct.** Wrapper of `holPairs_nodup`
(`SellingHolohedryCount`). -/
theorem sa_holPairs_nodup (r : Fin 6) : (holPairs r).Nodup :=
  holPairs_nodup r

/-- SS-11.39. **The listed families are distinct (item 1).** For a superbase `v` of `L` and pairs
`p, p'` of the table of graph `r`, the signed families `tableFamily v p s` and `tableFamily v p'
s'` agree only when `p = p'` and `s = s'`. Together with `holPairs_nodup`: distinct listed
superbases, distinct permutations and the two signs give distinct families. Wrapper of
`tableFamily_injective` (`SellingHolohedryCount`). -/
theorem sa_tableFamily_injective (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase (span ℤ (Set.range b)) v)
    {r : Fin 6} {p p' : (Fin 4 → Fin 4 → ℤ) × (Fin 4 → Fin 4)} (hp : p ∈ holPairs r)
    (hp' : p' ∈ holPairs r) {s s' : Bool} (h : tableFamily v p s = tableFamily v p' s') :
    p = p' ∧ s = s' :=
  tableFamily_injective b hv hp hp' h

/-- SS-11.40. **Every new Selling parameter is `0` or an old one.** For a listed pair `(x, f)` of
graph `r`, the inner product of vectors `sbFst n` and `sbSnd n` of the family `k ↦ Σᵢ x (f k) i •
vᵢ` is `-p_τ` for the old Selling parameter `p_τ` of `v` with `τ = tauOf r x f n`, or `0` when `τ
= 6`. Wrapper of `inner_tableFamily` (`SellingHolohedryCount`). -/
theorem sa_inner_tableFamily {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) {r : Fin 6}
    (hr : sellingGraph v = sellingGraphRep r) {x : Fin 4 → Fin 4 → ℤ} {f : Fin 4 → Fin 4}
    (hp : (x, f) ∈ holPairs r) (n : Fin 6) :
    ⟪sellingComb v (x (f (sbFst n))), sellingComb v (x (f (sbSnd n)))⟫ =
      if h : tauOf r x f n < 6 then -sellingParam v ⟨tauOf r x f n, h⟩ else 0 :=
  inner_tableFamily hv hr hp n

/-- SS-11.41. **Order of the holohedry.** If `v` is an obtuse superbase of `L` with Selling graph
`r`, the number of lattice isometries of `L` is `holCount r (sellingColor v)`: twice the number of
listed pairs `(x, f)` whose relabelling of the Selling parameters preserves them. Wrapper of
`card_latticeIsometry_eq_holCount` (`SellingHolohedryCount`). -/
theorem sa_card_latticeIsometry_eq_holCount
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) = holCount r (sellingColor v) :=
  card_latticeIsometry_eq_holCount b hv hObt r hr

/-- SS-11.42. **The seven holohedry orders.** Every lattice in `ℝ³` has a holohedry of order `2,
4, 8, 12, 16, 24` or `48`. Wrapper of `card_latticeIsometry_mem` (`SellingHolohedryCount`). -/
theorem sa_card_latticeIsometry_mem (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) ∈ [2, 4, 8, 12, 16, 24, 48] :=
  card_latticeIsometry_mem b

/-- SS-11.43. **Lattice-system label determined by holohedry order.** For every lattice in `ℝ³`
exactly one of the seven lattice systems has holohedry order equal to the number of lattice
isometries. This labels the lattice system by the order of its holohedry, using that the seven
orders are distinct; it does not identify the holohedry with the named point group (for example
that an order-12 holohedry is `D₃d` or an order-24 one `D₆ₕ`). The substantive result is
`card_latticeIsometry_mem`. Wrapper of `existsUnique_latticeSystem` (`SellingHolohedryCount`). -/
theorem sa_existsUnique_latticeSystem (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃! S : LatticeSystem, Nat.card (LatticeIsometry (span ℤ (Set.range b))) = S.holohedryOrder :=
  existsUnique_latticeSystem b

end Lattice

end Coelestis.SolidState
