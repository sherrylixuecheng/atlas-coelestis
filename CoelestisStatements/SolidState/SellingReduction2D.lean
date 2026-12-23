import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Logic.Relation
import Mathlib.Tactic
import CoelestisStatements.SolidState.PlanarBravais

/-!
# Selling reduction of planar lattices and the five planar Bravais types

**Theory.** Selling (1874) reduction in dimension two: every lattice in the Euclidean plane has an
*obtuse superbase*, reached from any superbase by finitely many Selling moves. The three
*Selling parameters* (conorms) `pᵢⱼ = -⟪vᵢ, vⱼ⟫` of an obtuse superbase are nonnegative, satisfy
`‖vᵢ‖² = Σ_{j ≠ i} pᵢⱼ`, and their zero and equality pattern gives the Bravais type of SS-10.

**Setting.** The ambient space is `EuclideanSpace ℝ (Fin 2)`. The lattice is
`L = Submodule.span ℤ (Set.range b)` for an `ℝ`-basis `b : Module.Basis (Fin 2) ℝ _`.
A superbase of `L` is a family `v : Fin 3 → ℝ²` with `v 0 + v 1 + v 2 = 0` and `ℤ`-span `L`
(`IsPlanarSuperbase`); any two of its vectors then form a `ℤ`-basis of `L`
(`IsPlanarSuperbase.span_pair`, `IsPlanarSuperbase.linearIndependent_pair` for the pair
`(v₀, -v₁)` used below). It is obtuse when `⟪vᵢ, vⱼ⟫ ≤ 0` for all `i ≠ j`.

**Selling move in dimension two.** For `i ≠ j` and `k` the third index,
`planarSellingMove v i j` replaces `vᵢ` by `-vᵢ`, keeps `vⱼ` and replaces `vₖ` by `vₖ + 2vᵢ`
(which equals `vᵢ - vⱼ` when the three vectors sum to zero). The planar move adds `2vᵢ` to the one
remaining vector, where the three-dimensional move of SS-31 adds `vᵢ` to each of the two
remaining vectors; in both cases the vector sum is unchanged. The move preserves the `ℤ`-span
(`span_planarSellingMove`) and, for vectors summing to zero, lowers `Σ ‖vₖ‖²` by exactly
`4⟪vᵢ, vⱼ⟫` (`planarSuperbaseNormSum_sellingMove`; in dimension three the drop is `2⟪vᵢ, vⱼ⟫`).

**Results.**
* `planar_selling_reduction_superbase`, `planar_selling_reduction`,
  `exists_obtuse_planar_superbase`: Selling reduction in the plane, from every superbase and from
  the superbase `(-(b₀ + b₁), b₀, b₁)` of a basis.
* `norm_sq_eq_sum_sellingConorm` (any finite family summing to zero in any real inner-product
  space): `‖vᵢ‖² = Σ_{j ≠ i} pᵢⱼ`; `sellingConorm_nonneg`: `pᵢⱼ ≥ 0` for an obtuse superbase.
* `planar_gram_sellingConorm`: for `v₀ + v₁ + v₂ = 0` the Gram data of the pair `(v₀, -v₁)` are
  `a = p₀₁ + p₀₂`, `b = p₀₁`, `c = p₀₁ + p₁₂`.
* `exists_sorted_obtuse_planar_superbase`: relabelling an obtuse superbase gives one with
  `p₀₁ ≤ p₀₂ ≤ p₁₂`; then `(a, b, c)` is Lagrange–Gauss reduced, `0 ≤ 2b ≤ a ≤ c`.
* `obtuse_superbase_of_gauss_reduced`: conversely, a reduced pair `(x, y)` with
  `0 ≤ 2⟪x, y⟫ ≤ ⟪x, x⟫ ≤ ⟪y, y⟫` gives the obtuse superbase `(x, -y, y - x)` with conorms
  `(⟪x, y⟫, ⟪x, x⟫ - ⟪x, y⟫, ⟪y, y⟫ - ⟪x, y⟫)`.
* Conorm patterns for sorted conorms `p ≤ q ≤ r` with Gram data `(p + q, p, p + r)`, using the
  holohedries of SS-10:
  `0 < p < q < r` oblique; `p = 0 < q < r` primitive rectangular; `p = 0 < q = r` square;
  `0 < p = q < r` centred rectangular (reduced form `2b = a < c`); `0 < p < q = r` centred
  rectangular (rhombic form `a = c`); `0 < p = q = r` hexagonal
  (`holohedry_sellingConorm_oblique`, …, `holohedry_sellingConorm_hexagonal`).
  In words: no conorm zero and no two equal, oblique; one conorm zero, rectangular, square if the
  other two are equal; exactly two equal and none zero, centred rectangular; all three equal,
  hexagonal. At most one conorm vanishes, since `a = p + q > 0`.
* `bravais_of_sorted_sellingConorm`, `planar_selling_bravais`: every planar lattice has a sorted
  obtuse superbase whose pair `(w₀, -w₁)` is a `ℤ`-basis of the lattice with Gram data given by
  the conorms, and the holohedry of these Gram data is one of the explicit SS-10 forms.

**Proof sketch.** The move identities are finite computations over `Fin 3`. Termination is the
argument of SS-31: superbases with `Σ ‖vᵢ‖² ≤ C` lie in `L ∩ closedBall 0 (1 + |C|)`, which is
finite (`ZSpan.setFinite_inter`), and a Selling step strictly lowers the sum. The conorm identity
is `⟪vᵢ, Σⱼ vⱼ⟫ = 0`. Sorting uses at most three transpositions of the labels. The Bravais forms
are those of SS-10 (`planar_bravais_classification`, `holohedry_oblique`, …) at
`(a, b, c) = (p + q, p, p + r)`.

**Assumptions.** Only that `b` is an `ℝ`-basis of `ℝ²`; no integrality of the Gram matrix.

**Not covered.** Uniqueness of the obtuse superbase (up to the known ambiguities, e.g. when a
conorm vanishes); invariance of the Bravais type under change of basis (GL(2, ℤ)), which SS-10
also leaves open, so the identification of the two centred-rectangular patterns as one type is
taken from SS-10's table rather than proved; equality of the lattice point group with the
Gram holohedry; Voronoi cells and Delaunay sorts in the plane; bounds on the number of steps; the
derivation of the existence statement from the vendored Gauss reduction (the converse lemma
`obtuse_superbase_of_gauss_reduced` is stated at the level of a pair of vectors only). The
Selling move and superbase definitions of SS-31 are specific to dimension three and are not
reused; the definitions here are their planar analogues.

Catalogue id: SS-44 (planar SS-31 analogue, extends SS-10). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- A superbase of a lattice `L ⊆ ℝ²`: three vectors summing to zero whose `ℤ`-span is `L`. -/
def IsPlanarSuperbase (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∑ i, v i = 0 ∧ span ℤ (Set.range v) = L

/-- A planar superbase is obtuse when all inner products of distinct vectors are `≤ 0`. -/
def IsObtusePlanarSuperbase (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 0

/-- The Selling norm sum `Σᵢ ‖vᵢ‖²` of a planar superbase. -/
noncomputable def planarSuperbaseNormSum (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Planar Selling move at `(i, j)`: `vᵢ ↦ -vᵢ`, `vⱼ ↦ vⱼ`, `vₖ ↦ vₖ + 2vᵢ` for the third `k`. -/
def planarSellingMove (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (i j : Fin 3) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  fun k => if k = i then -v i else if k = j then v j else v k + v i + v i

/-- One planar Selling step: the move at a pair of distinct vectors with positive inner
product. -/
def PlanarSellingStep (v w : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < ⟪v i, v j⟫ ∧ w = planarSellingMove v i j

/-- The superbase `(-(b₀ + b₁), b₀, b₁)` attached to a basis `b` of `ℝ²`. -/
noncomputable def planarSuperbaseOfBasis
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![-(b 0 + b 1), b 0, b 1]

/-- Selling parameter (conorm) `pᵢⱼ = -⟪vᵢ, vⱼ⟫` of a family of vectors. -/
noncomputable def sellingConorm {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ι → V) (i j : ι) : ℝ :=
  -⟪v i, v j⟫

section Move

variable (v : Fin 3 → EuclideanSpace ℝ (Fin 2))

theorem planarSellingMove_left (i j : Fin 3) : planarSellingMove v i j i = -v i := by
  sorry

theorem planarSellingMove_right {i j : Fin 3} (hij : i ≠ j) :
    planarSellingMove v i j j = v j := by
  sorry

theorem planarSellingMove_other {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
    planarSellingMove v i j k = v k + v i + v i := by
  sorry

/-- The planar Selling move preserves the vector sum. -/
theorem sum_planarSellingMove {i j : Fin 3} (hij : i ≠ j) :
    ∑ k, planarSellingMove v i j k = ∑ k, v k := by
  sorry

/-- The planar Selling move preserves the `ℤ`-span. -/
theorem span_planarSellingMove {i j : Fin 3} (hij : i ≠ j) :
    span ℤ (Set.range (planarSellingMove v i j)) = span ℤ (Set.range v) := by
  sorry

/-- Exact norm-sum identity: for three vectors summing to zero, the planar Selling move at
`(i, j)` lowers `Σ ‖vₖ‖²` by exactly `4⟪vᵢ, vⱼ⟫`. -/
theorem planarSuperbaseNormSum_sellingMove (hSum : ∑ k, v k = 0) {i j : Fin 3} (hij : i ≠ j) :
    planarSuperbaseNormSum (planarSellingMove v i j) =
      planarSuperbaseNormSum v - 4 * ⟪v i, v j⟫ := by
  sorry

end Move

/-- A planar Selling move turns a superbase of `L` into a superbase of `L`. -/
theorem IsPlanarSuperbase.sellingMove {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsPlanarSuperbase L v) {i j : Fin 3}
    (hij : i ≠ j) : IsPlanarSuperbase L (planarSellingMove v i j) := by
  sorry

/-- Relabelling a superbase by a permutation gives a superbase of the same lattice. -/
theorem IsPlanarSuperbase.comp_equiv {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsPlanarSuperbase L v)
    (σ : Equiv.Perm (Fin 3)) : IsPlanarSuperbase L (v ∘ ⇑σ) := by
  sorry

/-- Relabelling an obtuse superbase by a permutation keeps it obtuse. -/
theorem IsObtusePlanarSuperbase.comp_equiv {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hObt : IsObtusePlanarSuperbase v) (σ : Equiv.Perm (Fin 3)) :
    IsObtusePlanarSuperbase (v ∘ ⇑σ) := by
  sorry

/-- The pair `(v₀, -v₁)` of a planar superbase spans the lattice over `ℤ`. -/
theorem IsPlanarSuperbase.span_pair {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsPlanarSuperbase L v) :
    span ℤ (Set.range ![v 0, -v 1]) = L := by
  sorry

/-- The pair `(v₀, -v₁)` of a superbase of a full planar lattice is `ℝ`-linearly independent;
with `IsPlanarSuperbase.span_pair` it is a `ℤ`-basis of the lattice. -/
theorem IsPlanarSuperbase.linearIndependent_pair
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsPlanarSuperbase (span ℤ (Set.range b)) v) :
    LinearIndependent ℝ ![v 0, -v 1] := by
  sorry

/-- The superbase attached to a basis of `ℝ²` is a superbase of the lattice. -/
theorem planarSuperbaseOfBasis_isSuperbase
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarSuperbase (span ℤ (Set.range b)) (planarSuperbaseOfBasis b) := by
  sorry

/-- Discreteness: only finitely many planar superbases of a lattice have norm sum at most
`C`. -/
theorem finite_planar_superbases_normSum_le
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (C : ℝ) :
    {w | IsPlanarSuperbase (span ℤ (Set.range b)) w ∧ planarSuperbaseNormSum w ≤ C}.Finite := by
  sorry

/-- **Planar Selling reduction (superbase form).** From every superbase of a lattice in `ℝ²`,
finitely many Selling steps reach an obtuse superbase of the same lattice. -/
theorem planar_selling_reduction_superbase
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hv : IsPlanarSuperbase (span ℤ (Set.range b)) v) :
    ∃ w, Relation.ReflTransGen PlanarSellingStep v w ∧
      IsPlanarSuperbase (span ℤ (Set.range b)) w ∧ IsObtusePlanarSuperbase w := by
  sorry

/-- **Planar Selling reduction.** Starting from the superbase `(-(b₀ + b₁), b₀, b₁)` of any
basis `b` of `ℝ²`, finitely many Selling steps reach an obtuse superbase of the same lattice. -/
theorem planar_selling_reduction (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ w, Relation.ReflTransGen PlanarSellingStep (planarSuperbaseOfBasis b) w ∧
      IsPlanarSuperbase (span ℤ (Set.range b)) w ∧ IsObtusePlanarSuperbase w := by
  sorry

/-- Every lattice in `ℝ²` has an obtuse superbase. -/
theorem exists_obtuse_planar_superbase (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ w, IsPlanarSuperbase (span ℤ (Set.range b)) w ∧ IsObtusePlanarSuperbase w := by
  sorry

/-! ### Conorms -/

/-- For any finite family summing to zero in a real inner-product space,
`‖vᵢ‖² = Σ_{j ≠ i} pᵢⱼ` with `pᵢⱼ = -⟪vᵢ, vⱼ⟫`. -/
theorem norm_sq_eq_sum_sellingConorm {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : ι → V) (hSum : ∑ i, v i = 0)
    (i : ι) : ‖v i‖ ^ 2 = ∑ j ∈ Finset.univ.erase i, sellingConorm v i j := by
  sorry

/-- The conorms of an obtuse planar superbase are nonnegative. -/
theorem sellingConorm_nonneg {v : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hObt : IsObtusePlanarSuperbase v) {i j : Fin 3} (hij : i ≠ j) :
    0 ≤ sellingConorm v i j := by
  sorry

/-- For `v₀ + v₁ + v₂ = 0`, the Gram data of the pair `(v₀, -v₁)` in terms of the conorms:
`⟪v₀, v₀⟫ = p₀₁ + p₀₂`, `⟪v₀, -v₁⟫ = p₀₁`, `⟪-v₁, -v₁⟫ = p₀₁ + p₁₂`. -/
theorem planar_gram_sellingConorm (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hSum : ∑ i, v i = 0) :
    ⟪v 0, v 0⟫ = sellingConorm v 0 1 + sellingConorm v 0 2 ∧
      ⟪v 0, -v 1⟫ = sellingConorm v 0 1 ∧
      ⟪-v 1, -v 1⟫ = sellingConorm v 0 1 + sellingConorm v 1 2 := by
  sorry

/-- Every obtuse planar superbase can be relabelled so that `p₀₁ ≤ p₀₂ ≤ p₁₂`. -/
theorem exists_sorted_obtuse_planar_superbase {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    {v : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hv : IsPlanarSuperbase L v)
    (hObt : IsObtusePlanarSuperbase v) :
    ∃ w, IsPlanarSuperbase L w ∧ IsObtusePlanarSuperbase w ∧
      sellingConorm w 0 1 ≤ sellingConorm w 0 2 ∧ sellingConorm w 0 2 ≤ sellingConorm w 1 2 := by
  sorry

/-- Conversely, a Lagrange–Gauss reduced pair `(x, y)`, `0 ≤ 2⟪x, y⟫ ≤ ⟪x, x⟫ ≤ ⟪y, y⟫`, gives
the obtuse superbase `(x, -y, y - x)` of the lattice it spans, with sorted conorms
`(⟪x, y⟫, ⟪x, x⟫ - ⟪x, y⟫, ⟪y, y⟫ - ⟪x, y⟫)`. -/
theorem obtuse_superbase_of_gauss_reduced {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))}
    (x y : EuclideanSpace ℝ (Fin 2)) (hSpan : span ℤ (Set.range ![x, y]) = L)
    (hb : 0 ≤ ⟪x, y⟫) (hRed : 2 * ⟪x, y⟫ ≤ ⟪x, x⟫) (hOrder : ⟪x, x⟫ ≤ ⟪y, y⟫) :
    IsPlanarSuperbase L ![x, -y, y - x] ∧ IsObtusePlanarSuperbase ![x, -y, y - x] ∧
      sellingConorm ![x, -y, y - x] 0 1 = ⟪x, y⟫ ∧
      sellingConorm ![x, -y, y - x] 0 2 = ⟪x, x⟫ - ⟪x, y⟫ ∧
      sellingConorm ![x, -y, y - x] 1 2 = ⟪y, y⟫ - ⟪x, y⟫ := by
  sorry

/-! ### The five planar Bravais types from the conorm pattern -/

/-- Sorted conorms `0 ≤ p ≤ q ≤ r` with `p + q > 0` give Lagrange–Gauss reduced Gram data
`(p + q, p, p + r)`, whose holohedry is one of the SS-10 forms. -/
theorem bravais_of_sorted_sellingConorm {p q r : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hPos : 0 < p + q) : IsPlanarBravaisHolohedry (holohedry (p + q) p (p + r)) := by
  sorry

/-- No conorm zero and no two equal (`0 < p < q < r`): oblique. -/
theorem holohedry_sellingConorm_oblique {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) :
    holohedry (p + q) p (p + r) = ↑obliqueHolohedry := by
  sorry

/-- One conorm zero, the other two distinct (`p = 0 < q < r`): primitive rectangular. -/
theorem holohedry_sellingConorm_rectangular {p q r : ℝ} (hp : p = 0) (hq : 0 < q)
    (hqr : q < r) : holohedry (p + q) p (p + r) = ↑rectangularHolohedry := by
  sorry

/-- One conorm zero, the other two equal (`p = 0 < q = r`): square. -/
theorem holohedry_sellingConorm_square {p q r : ℝ} (hp : p = 0) (hq : 0 < q) (hqr : q = r) :
    holohedry (p + q) p (p + r) = ↑squareHolohedry := by
  sorry

/-- The two smallest conorms equal and positive, the third larger (`0 < p = q < r`): centred
rectangular in the reduced form `2b = a < c`. -/
theorem holohedry_sellingConorm_centredRectangular {p q r : ℝ} (hp : 0 < p) (hpq : p = q)
    (hqr : q < r) : holohedry (p + q) p (p + r) = ↑centredRectangularHolohedry := by
  sorry

/-- The two largest conorms equal, the smallest positive and smaller (`0 < p < q = r`): centred
rectangular in the rhombic form `a = c`. -/
theorem holohedry_sellingConorm_rhombic {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q = r) :
    holohedry (p + q) p (p + r) = ↑rhombicHolohedry := by
  sorry

/-- All three conorms equal and positive (`0 < p = q = r`): hexagonal. -/
theorem holohedry_sellingConorm_hexagonal {p q r : ℝ} (hp : 0 < p) (hpq : p = q) (hqr : q = r) :
    holohedry (p + q) p (p + r) = ↑hexagonalHolohedry := by
  sorry

/-- **Planar Selling reduction and the five Bravais types.** Every lattice in `ℝ²` has an obtuse
superbase `w` with sorted conorms `p₀₁ ≤ p₀₂ ≤ p₁₂`; the pair `(w₀, -w₁)` is a `ℤ`-basis of the
lattice whose Gram data are `(p₀₁ + p₀₂, p₀₁, p₀₁ + p₁₂)`, and their holohedry is one of the
explicit SS-10 forms. -/
theorem planar_selling_bravais (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ w, IsPlanarSuperbase (span ℤ (Set.range b)) w ∧ IsObtusePlanarSuperbase w ∧
      sellingConorm w 0 1 ≤ sellingConorm w 0 2 ∧ sellingConorm w 0 2 ≤ sellingConorm w 1 2 ∧
      span ℤ (Set.range ![w 0, -w 1]) = span ℤ (Set.range b) ∧
      LinearIndependent ℝ ![w 0, -w 1] ∧
      ⟪w 0, w 0⟫ = sellingConorm w 0 1 + sellingConorm w 0 2 ∧
      ⟪w 0, -w 1⟫ = sellingConorm w 0 1 ∧
      ⟪-w 1, -w 1⟫ = sellingConorm w 0 1 + sellingConorm w 1 2 ∧
      IsPlanarBravaisHolohedry (holohedry ⟪w 0, w 0⟫ ⟪w 0, -w 1⟫ ⟪-w 1, -w 1⟫) := by
  sorry

end Coelestis.SolidState
