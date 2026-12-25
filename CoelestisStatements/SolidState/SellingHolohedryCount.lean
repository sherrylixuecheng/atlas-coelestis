import CoelestisStatements.SolidState.SellingHolohedry

/-!
# Orders of the lattice point groups in three dimensions (SS-11)

**Theory.** Let `L ⊆ ℝ³` be a lattice with an obtuse superbase `v` whose Selling graph is one of the
six representative graphs `r` (SS-11.7). Its holohedry (the group of linear isometries of `ℝ³`
mapping `L` onto `L`) has order

  `|Hol(L)| = holCount r (sellingColor v)`,

twice the number of pairs `(x, f)` (a listed superbase `x` of `superbaseTable r` and a permutation
`f`) whose induced relabelling of the six Selling parameters preserves them. The colouring
`sellingColor v` records which Selling parameters are equal. Every lattice in `ℝ³` therefore has
holohedry of order `2, 4, 8, 12, 16, 24` or `48`, and exactly one of the seven lattice systems has
that holohedry order (`existsUnique_latticeSystem`).

**Setting.** `L = span ℤ (Set.range b)` for a real basis `b` of `EuclideanSpace ℝ (Fin 3)`.

**Proof.**
* *Distinct families (item 1).* The signed permuted table families `± (x ∘ f)` are pairwise
  distinct (`tableFamily_injective`): coordinates relative to `v` with first coordinate `0` are
  unique (`sellingComb_zero_coeff`), and the kernel checks that the integer codes of the
  `2 · 24 · |table|` signed coordinate matrices are pairwise distinct.
* *Selling parameters of a listed family (item 2).* By the Gram identity (SS-11.15), the inner
  product of vectors `a, b` of `x ∘ f` is `Σₘ pₘ · coefD x f n m`. The kernel checks that on the
  edges of `r` this coefficient row is `0` or `-e_τ` (`coefOK`), so each new Selling parameter is `0`
  or the old parameter `p_τ` (`inner_tableFamily`).
* *Count (item 3).* Lattice isometries correspond to Gram-equal superbases (SS-11.37), which are
  exactly the signed permuted families satisfying `holCond` (SS-11.38 and item 2). A kernel check
  over all `720` colourings `c` with `c m ≤ m` that separate edges from non-edges bounds the
  possible values of `holCount`.
* *Lattice systems (item 4).* The seven holohedry orders are pairwise distinct, so the order
  determines the lattice system. This labels the lattice system by the order of its holohedry; the
  isomorphism type of the group is not identified here.

**Not covered.** The Bravais types (arithmetic classes).

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-! ### Definitions -/

/-- The `24` permutations of `Fin 4`, as functions. -/
def permFns : List (Fin 4 → Fin 4) :=
  [![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1], ![1, 0, 2, 3], ![1, 0, 3, 2], ![1, 2, 0, 3], ![1, 2, 3, 0], ![1, 3, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 3], ![2, 1, 3, 0], ![2, 3, 0, 1], ![2, 3, 1, 0], ![3, 0, 1, 2], ![3, 0, 2, 1], ![3, 1, 0, 2], ![3, 1, 2, 0], ![3, 2, 0, 1], ![3, 2, 1, 0]]

/-- The pairs `(x, f)` of a listed superbase of graph `r` and a permutation. -/
def holPairs (r : Fin 6) : List ((Fin 4 → Fin 4 → ℤ) × (Fin 4 → Fin 4)) :=
  (superbaseTable r).flatMap fun x => permFns.map fun f => (x, f)

/-- The family `k ↦ ± Σᵢ x (f k) i • vᵢ` (sign `+` when `s = true`). -/
noncomputable def tableFamily (v : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (p : (Fin 4 → Fin 4 → ℤ) × (Fin 4 → Fin 4)) (s : Bool) : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  if s then (fun k => sellingComb v (p.1 (p.2 k))) else -(fun k => sellingComb v (p.1 (p.2 k)))

/-- Gram coefficient: `⟪(x ∘ f) a, (x ∘ f) b⟫ = Σₘ pₘ · coefD x f n m` for the pair `n = {a, b}`. -/
def coefD (x : Fin 4 → Fin 4 → ℤ) (f : Fin 4 → Fin 4) (n m : Fin 6) : ℤ :=
  (x (f (sbFst n)) (sbFst m) - x (f (sbFst n)) (sbSnd m)) *
    (x (f (sbSnd n)) (sbFst m) - x (f (sbSnd n)) (sbSnd m))

/-- The old Selling parameter that pair `n` of the family `x ∘ f` carries: the first edge `m` of
`r` with coefficient `-1`, or `6` if there is none. -/
def tauOf (r : Fin 6) (x : Fin 4 → Fin 4 → ℤ) (f : Fin 4 → Fin 4) (n : Fin 6) : ℕ :=
  match (List.finRange 6).find? (fun m => sellingGraphRep r m && coefD x f n m == -1) with
  | some m => m.val
  | none => 6

/-- The relabelling `t` of Selling parameters preserves a colouring `c` of the six pairs: pair `n`
takes parameter `t n` of the same colour, or is a non-edge of `r` when `t n = 6`. -/
def holCond (r : Fin 6) (c : Fin 6 → ℕ) (t : Fin 6 → ℕ) : Bool :=
  (List.finRange 6).all fun n => if h : t n < 6 then c ⟨t n, h⟩ == c n else !sellingGraphRep r n

/-- Twice the number of pairs `(x, f)` whose relabelling preserves the colouring `c`. -/
def holCount (r : Fin 6) (c : Fin 6 → ℕ) : ℕ :=
  2 * ((holPairs r).filter fun p => holCond r c (tauOf r p.1 p.2)).length

/-- The colour of pair `m`: the least pair with the same Selling parameter. -/
noncomputable def sellingColor (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (m : Fin 6) : ℕ :=
  ((Finset.univ.filter fun n => sellingParam v n = sellingParam v m).min' ⟨m, by simp⟩).val

/-- The seven lattice systems of three-dimensional lattices. -/
inductive LatticeSystem
  | triclinic
  | monoclinic
  | orthorhombic
  | rhombohedral
  | tetragonal
  | hexagonal
  | cubic

/-- Order of the holohedry of each lattice system (`Cᵢ, C₂ₕ, D₂ₕ, D₃d, D₄ₕ, D₆ₕ, Oₕ`). -/
def LatticeSystem.holohedryOrder : LatticeSystem → ℕ
  | .triclinic => 2
  | .monoclinic => 4
  | .orthorhombic => 8
  | .rhombohedral => 12
  | .tetragonal => 16
  | .hexagonal => 24
  | .cubic => 48

/-- **The pairs of the table are distinct.** -/
theorem holPairs_nodup (r : Fin 6) : (holPairs r).Nodup := by
  sorry

/-- **Every new Selling parameter is `0` or an old one.** For a listed pair `(x, f)` of graph `r`,
the inner product of vectors `sbFst n` and `sbSnd n` of the family `k ↦ Σᵢ x (f k) i • vᵢ` is
`-p_τ` for the old Selling parameter `p_τ` of `v` with `τ = tauOf r x f n`, or `0` when
`τ = 6`. -/
theorem inner_tableFamily {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) {r : Fin 6}
    (hr : sellingGraph v = sellingGraphRep r) {x : Fin 4 → Fin 4 → ℤ} {f : Fin 4 → Fin 4}
    (hp : (x, f) ∈ holPairs r) (n : Fin 6) :
    ⟪sellingComb v (x (f (sbFst n))), sellingComb v (x (f (sbSnd n)))⟫ =
      if h : tauOf r x f n < 6 then -sellingParam v ⟨tauOf r x f n, h⟩ else 0 := by
  sorry

/-- **The listed families are distinct (item 1).** For a superbase `v` of `L` and pairs `p, p'` of
the table of graph `r`, the signed families `tableFamily v p s` and `tableFamily v p' s'` agree only
when `p = p'` and `s = s'`. Together with `holPairs_nodup`: distinct listed superbases, distinct
permutations and the two signs give distinct families. -/
theorem tableFamily_injective (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase (span ℤ (Set.range b)) v)
    {r : Fin 6} {p p' : (Fin 4 → Fin 4 → ℤ) × (Fin 4 → Fin 4)} (hp : p ∈ holPairs r)
    (hp' : p' ∈ holPairs r) {s s' : Bool} (h : tableFamily v p s = tableFamily v p' s') :
    p = p' ∧ s = s' := by
  sorry

/-- **Order of the holohedry.** If `v` is an obtuse superbase of `L` with Selling graph `r`, the
number of lattice isometries of `L` is `holCount r (sellingColor v)`: twice the number of listed
pairs `(x, f)` whose relabelling of the Selling parameters preserves them. -/
theorem card_latticeIsometry_eq_holCount
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) (r : Fin 6)
    (hr : sellingGraph v = sellingGraphRep r) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) = holCount r (sellingColor v) := by
  sorry

/-- **The seven holohedry orders.** Every lattice in `ℝ³` has a holohedry of order `2, 4, 8, 12,
16, 24` or `48`. -/
theorem card_latticeIsometry_mem (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    Nat.card (LatticeIsometry (span ℤ (Set.range b))) ∈ [2, 4, 8, 12, 16, 24, 48] := by
  sorry

/-- **Lattice-system label determined by holohedry order.** For every lattice in `ℝ³` exactly one
of the seven lattice systems has holohedry order equal to the number of lattice isometries. This
labels the lattice system by the order of its holohedry, using that the seven orders are distinct;
it does not identify the holohedry with the named point group (for example that an order-12
holohedry is `D₃d` or an order-24 one `D₆ₕ`). The substantive result is
`card_latticeIsometry_mem`. -/
theorem existsUnique_latticeSystem (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃! S : LatticeSystem, Nat.card (LatticeIsometry (span ℤ (Set.range b))) = S.holohedryOrder := by
  sorry

end Coelestis.SolidState
