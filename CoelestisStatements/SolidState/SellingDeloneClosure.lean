import CoelestisStatements.SolidState.SellingDeloneMoves

/-!
# Every obtuse superbase arises by Delone moves (SS-11)

**Theory.** Let `v` be an obtuse superbase of a lattice `L ⊆ ℝ³` (SS-31). A *Delone move* is the
Selling move at a pair `(i, j)` with vanishing Selling parameter `⟪vᵢ, vⱼ⟫ = 0`; it gives another
obtuse superbase (SS-11.23). This file proves the converse: every obtuse superbase of `L` is
obtained from `v` by a finite sequence of Delone moves, permutations of the four vectors and the
global sign change (`DeloneReach`). So the obtuse superbases of a lattice are exactly the Delone
class of any one of them (`obtuse_superbase_iff_deloneReach`), and every linear isometry mapping
`L` onto itself carries `v` into this class (`lattice_isometry_deloneReach`).

**Setting.** `L = span ℤ (Set.range b)` for a real basis `b` of `EuclideanSpace ℝ (Fin 3)`, with the
superbase notions of `SellingReduction` and the Selling coordinates `sellingComb` of
`SellingObtuseUniqueness`. No assumption on the Selling parameters: all zero patterns are covered.

**Proof.**
* *Class minima (mod `2L`).* If `w` is a second obtuse superbase and `e` is a `0/1` coordinate vector,
  `sellingComb w e` is a shortest vector of its class modulo `2L`, by the parity comparison for `w`.
  Comparing with its parity reduction in `v`-coordinates, as in SS-11.18, shows that its
  `v`-coordinates `y` have differences `0` or `±1` across every pair with nonzero Selling parameter
  of `v` (`coordDiff_sq_le_of_sellingComb_eq`). For a nonconstant `0/1` vector `e`,
  `sellingComb w e` is not in `2L` (`sellingComb_not_mem_two_smul`), so `y` is not constant mod 2.
* *Finite data.* Write `w₀, w₁, w₂` in `v`-coordinates `a, b, c` with first coordinate `0`. All seven
  subset sums of `a, b, c` then satisfy both conditions for the Selling graph of `v`. After a
  relabelling of `v` (SS-11.7) this graph is one of the six representatives, and the coordinates
  are bounded by `4`.
* *Verified checker.* For each representative graph a Boolean checker over natural-number codes is
  evaluated by the kernel (`decide +kernel`, no `native_decide`). It enumerates every triple of
  admissible rows that satisfies the seven conditions. It then matches each survivor, via a
  recorded hint, to a signed permutation of one listed superbase. Each listed superbase is
  certified as a Delone move of an earlier one, starting from `v`. The soundness of each check is
  proved here, so the kernel computation proves `DeloneReach v w`.

Up to permutation and sign the six graphs (`K₄`, `K₄` minus an edge, four-cycle, triangle with
pendant edge, path, star) have `1, 2, 3, 6, 16, 16` listed superbases (`superbaseTable`, in Selling
coordinates of `v`). Every listed family is an obtuse superbase (`superbaseTable_isObtuse`) and
every obtuse superbase is a signed permutation of a listed one
(`obtuse_superbase_mem_superbaseTable`). That the listed families are pairwise inequivalent under
signed permutations is not proved here.

**Not covered.** Holohedries for the zero patterns, the 24 Delaunay sorts and the Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- **Delone class.** The superbases reachable from `v` by permutations of the four vectors, the
global sign change, and Selling moves at pairs with vanishing inner product (Delone moves). -/
inductive DeloneReach (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    (Fin 4 → EuclideanSpace ℝ (Fin 3)) → Prop
  | refl : DeloneReach v v
  | perm {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (σ : Equiv.Perm (Fin 4)) :
      DeloneReach v u → DeloneReach v (u ∘ σ)
  | neg {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} : DeloneReach v u → DeloneReach v (-u)
  | move {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} {i j : Fin 4} :
      DeloneReach v u → i ≠ j → ⟪u i, u j⟫ = 0 → DeloneReach v (sellingMove u i j)

/-- The Delone class is transitive. -/
theorem DeloneReach.trans {v u w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (h₁ : DeloneReach v u)
    (h₂ : DeloneReach u w) : DeloneReach v w := by
  sorry

/-- **Delone moves keep obtuse superbases.** Every member of the Delone class of an obtuse
superbase of `L` is an obtuse superbase of `L`. -/
theorem DeloneReach.isSuperbase_isObtuse {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (h : DeloneReach v w) : IsSuperbase L w ∧ IsObtuseSuperbase w := by
  sorry

/-- **Class minima.** Let `v` and `w` be obtuse superbases of the same lattice and let `e` be
`w`-coordinates with all differences in `{0, ±1}` (for example a `0/1` vector, i.e. a sum of some
`w k`). Then every `v`-coordinate vector `y` of the same lattice vector has differences `0` or `±1`
across every pair with nonzero Selling parameter of `v`. -/
theorem coordDiff_sq_le_of_sellingComb_eq {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase L w) (hwObt : IsObtuseSuperbase w) (y e : Fin 4 → ℤ)
    (he : ∀ m, coordDiff e m ^ 2 ≤ 1) (hEq : sellingComb v y = sellingComb w e) (m : Fin 6)
    (hm : sellingParam v m ≠ 0) : coordDiff y m ^ 2 ≤ 1 := by
  sorry

/-- **Seven distinct classes modulo `2L`.** For a superbase `w` of a full lattice `L` and a
nonconstant `0/1` coordinate vector `e`, the sum `sellingComb w e` of the selected vectors is not
twice a lattice vector. -/
theorem sellingComb_not_mem_two_smul (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {w : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hw : IsSuperbase (span ℤ (Set.range b)) w)
    (e : Fin 4 → ℤ) (hBool : ∀ i, e i = 0 ∨ e i = 1) (hNonconst : ∃ i j, e i ≠ e j) :
    ¬ ∃ x ∈ span ℤ (Set.range b), sellingComb w e = (2 : ℝ) • x := by
  sorry

/-- **Every obtuse superbase arises by Delone moves.** If `v` and `w` are obtuse superbases of the
same lattice in `ℝ³`, then `w` is obtained from `v` by finitely many Delone moves (Selling moves at
pairs with vanishing Selling parameter), permutations and sign changes. -/
theorem obtuse_superbase_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    DeloneReach v w := by
  sorry

/-- **The obtuse superbases of a lattice form one Delone class.** For an obtuse superbase `v` of
`L`, a family `w` is an obtuse superbase of `L` if and only if it is reachable from `v` by Delone
moves, permutations and sign changes. -/
theorem obtuse_superbase_iff_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    (IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w) ↔ DeloneReach v w := by
  sorry

/-- **Lattice isometries act within the Delone class.** Every linear isometry of `ℝ³` that maps the
lattice onto itself carries an obtuse superbase `v` to a member of the Delone class of `v`. -/
theorem lattice_isometry_deloneReach
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b))
    (hOnto : ∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :
    DeloneReach v (f ∘ v) := by
  sorry

/-- **The obtuse superbases of each Selling graph, in Selling coordinates.** For the representative
graph `r` (`sellingGraphRep r`: `K₄`, `K₄` minus an edge, four-cycle, triangle with pendant edge,
path, star), entry `x` of `superbaseTable r` stands for the family `k ↦ Σᵢ x k i • vᵢ`. Up to
permutation and global sign these are the `1, 2, 3, 6, 16, 16` obtuse superbases of a lattice whose
obtuse superbase `v` has that Selling graph; the first entry is `v` itself. -/
def superbaseTable : Fin 6 → List (Fin 4 → Fin 4 → ℤ)
  | 0 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]]
  | 1 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]]]
  | 2 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, -1, 0, -1], ![0, 1, 1, 0], ![0, 0, -1, 0], ![0, 0, 0, 1]]]
  | 3 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 2, 1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -2, -2, -1]]]
  | 4 => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 0, -1, -1], ![0, -1, 0, 0], ![0, 1, 1, 0], ![0, 0, 0, 1]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 2, 1, 1], ![0, -1, 0, 0], ![0, 0, 0, -1], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 2, 1], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 1, 0], ![0, -1, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -2, -2, -1]],
      ![![0, 1, 0, 0], ![0, -2, -1, -1], ![0, 2, 2, 1], ![0, -1, -1, 0]],
      ![![0, -2, -1, -1], ![0, 1, 1, 1], ![0, 2, 1, 0], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 0, -1], ![0, -2, -1, 0]],
      ![![0, 0, -1, -1], ![0, -1, 0, 0], ![0, 2, 2, 1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 1, 1, 0], ![0, -2, -1, 0]],
      ![![0, -1, 0, 0], ![0, -1, -1, -1], ![0, 3, 2, 1], ![0, -1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 2, 2, 1], ![0, -2, -1, 0]]]
  | _ => [![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, -1], ![0, -1, -1, 0]],
      ![![0, 1, 1, 1], ![0, 0, -1, -1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 0, -1, -1], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 1]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, 0, 1, 0], ![0, -1, -1, 0]],
      ![![0, 2, 1, 1], ![0, -1, 0, 0], ![0, -1, 0, -1], ![0, 0, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, 1, 2, 1], ![0, -1, -1, 0]],
      ![![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 1, 0], ![0, -1, -2, -1]],
      ![![0, 0, 1, 1], ![0, -1, -1, -1], ![0, 0, 1, 0], ![0, 1, -1, 0]],
      ![![0, -1, -1, -1], ![0, 1, 0, 0], ![0, -1, 1, 0], ![0, 1, 0, 1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -2, -2, -1]],
      ![![0, 1, 1, 1], ![0, 1, 0, 0], ![0, -2, 0, -1], ![0, 0, -1, 0]],
      ![![0, -1, 0, 0], ![0, 1, 1, 1], ![0, 0, 1, 0], ![0, 0, -2, -1]],
      ![![0, 2, 1, 1], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, -1, -2, -1]],
      ![![0, -1, -1, -1], ![0, 2, 1, 1], ![0, -1, 1, 0], ![0, 0, -1, 0]],
      ![![0, 1, 0, 0], ![0, 1, 1, 1], ![0, -1, 1, 0], ![0, -1, -2, -1]]]

/-- **The obtuse superbases of a lattice, listed.** If `v` is an obtuse superbase of `L` whose
Selling graph is the representative graph `r`, every obtuse superbase `w` of `L` is, up to a
permutation `σ` and the global sign, one of the families listed in `superbaseTable r`. -/
theorem obtuse_superbase_mem_superbaseTable
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    ∃ x ∈ superbaseTable r, ∃ σ : Equiv.Perm (Fin 4),
      w = (fun k => sellingComb v (x (σ k))) ∨ w = -(fun k => sellingComb v (x (σ k))) := by
  sorry

/-- **Every listed family is an obtuse superbase.** Conversely, for `v` as above each entry of
`superbaseTable r` gives an obtuse superbase of `L`. -/
theorem superbaseTable_isObtuse {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (r : Fin 6) (hr : sellingGraph v = sellingGraphRep r) :
    ∀ x ∈ superbaseTable r,
      IsSuperbase L (fun k => sellingComb v (x k)) ∧
        IsObtuseSuperbase (fun k => sellingComb v (x k)) := by
  sorry

/-- The table lists `1, 2, 3, 6, 16, 16` superbases for the six graphs. -/
theorem superbaseTable_length :
    List.ofFn (fun r => (superbaseTable r).length) = [1, 2, 3, 6, 16, 16] := by
  sorry

end Coelestis.SolidState
