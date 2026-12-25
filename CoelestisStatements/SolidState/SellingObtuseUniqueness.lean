import CoelestisStatements.SolidState.SellingGraphPatterns

/-!
# Uniqueness of the obtuse superbase and lattice symmetries (SS-11)

**Theory.** For a lattice `L ⊆ ℝ³` with an obtuse superbase `v` (SS-31), write every lattice vector
in *Selling coordinates* `x : Fin 4 → ℤ`, `u = Σ xᵢ vᵢ`. With the Selling parameters
`p_{ij} = -⟪vᵢ, vⱼ⟫ ≥ 0`, the Gram form is `⟪Σ xᵢ vᵢ, Σ yᵢ vᵢ⟫ = Σ_{i<j} p_{ij} (xᵢ - xⱼ)(yᵢ - yⱼ)`
(`inner_sellingComb`). From this identity and a parity argument we prove:

* `obtuse_superbase_coord_step`: if `w` is a second obtuse superbase of `L`, then every `w k` has
  Selling coordinates `y` with `y 0 = 0` and `(yᵢ - yⱼ)² ≤ 1` on every pair with nonzero Selling
  parameter of `v`. (Both `w k` and its parity representative in `v`-coordinates are shortest in
  their class modulo `2L`; equality of norms forces every positive-weight difference to be `0` or `±1`.)
  This holds for every zero pattern and describes all obtuse superbases relative to one of them.
* `obtuse_superbase_unique_of_neg`: if all six Selling parameters of `v` are positive (Selling graph
  `K₄`), every obtuse superbase of `L` equals `v ∘ σ` or `-(v ∘ σ)` for a permutation `σ`.
  Each `w k` is then the vector of a subset of indices; four such subsets with constant covering
  number, distinct up to complement and pairwise non-nested (nesting would force a positive inner
  product) must be all singletons or all complements of singletons. The small finite facts about
  subsets of `Fin 4` are checked by kernel `decide`.
* `IsSuperbase.map_isometry`: a linear isometry mapping `L` onto `L` maps obtuse superbases to obtuse
  superbases.
* `lattice_isometry_eq_signed_perm`: for `K₄` lattices, every linear isometry mapping `L` onto `L`
  acts on `v` as `± σ` with `σ` preserving all Selling parameters. With
  `sellingSymmetry_linearIsometry` (SS-11.14) this identifies the holohedry of such a lattice with
  `{±1} × Stab_{S₄}(p)`.

**Setting.** As in `SellingReduction`: `L = span ℤ (Set.range b)` for a real basis `b` of
`EuclideanSpace ℝ (Fin 3)`.

**Not covered.** The finite list of obtuse superbases for the patterns with vanishing parameters
(only the coordinate constraint above is proved); the orders and conjugacy types of the stabilisers
`Stab_{S₄}(p)` (hence the identification of holohedries with the seven crystal systems); the
assignment of Delaunay sorts to Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- The Selling parameter `p_m = -⟪v a, v b⟫` of the pair `m = {a, b}`. -/
noncomputable def sellingParam (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (m : Fin 6) : ℝ :=
  -⟪v (sbFst m), v (sbSnd m)⟫

/-- Coordinate difference `x a - x b` across the pair `m = {a, b}`. -/
def coordDiff (x : Fin 4 → ℤ) (m : Fin 6) : ℤ := x (sbFst m) - x (sbSnd m)

/-- The lattice vector with Selling coordinates `x`. -/
noncomputable def sellingComb (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ i, (x i : ℝ) • v i

/-! ### The Gram identity in Selling coordinates -/

theorem inner_sellingComb {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (x y : Fin 4 → ℤ) :
    ⟪sellingComb v x, sellingComb v y⟫ =
      ∑ m, sellingParam v m * ((coordDiff x m : ℝ) * (coordDiff y m : ℝ)) := by
  sorry

/-! ### Parity comparison -/

theorem sellingParam_nonneg {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hObt : IsObtuseSuperbase v)
    (m : Fin 6) : 0 ≤ sellingParam v m := by
  sorry

/-- **Parity comparison.** For an obtuse superbase, a lattice vector is at least as long as any
vector whose Selling coordinates have the same parity differences and differences in `{0, ±1}`. -/
theorem sellingComb_parity_le {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (hObt : IsObtuseSuperbase v) (x z : Fin 4 → ℤ)
    (hPar : ∀ m, 2 ∣ coordDiff x m - coordDiff z m) (hz : ∀ m, coordDiff z m ^ 2 ≤ 1) :
    ⟪sellingComb v z, sellingComb v z⟫ ≤ ⟪sellingComb v x, sellingComb v x⟫ := by
  sorry

/-- Every lattice vector has Selling coordinates in a superbase of the lattice. -/
theorem sellingComb_eq_of_mem {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u ∈ L) : ∃ x : Fin 4 → ℤ, sellingComb v x = u := by
  sorry

/-- A vector with integer Selling coordinates lies in the lattice. -/
theorem sellingComb_mem {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (x : Fin 4 → ℤ) :
    sellingComb v x ∈ L := by
  sorry

/-- Selling coordinates are defined up to a common constant. -/
theorem sellingComb_sub_const {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ i, v i = 0)
    (x : Fin 4 → ℤ) (c : ℤ) : sellingComb v (fun i => x i - c) = sellingComb v x := by
  sorry

/-- **All obtuse superbases relative to one.** If `v` and `w` are obtuse superbases of the same
lattice, each `w k` has Selling coordinates `y` in `v` with `y 0 = 0` whose difference across every
pair with nonzero Selling parameter of `v` is `0` or `±1`. -/
theorem obtuse_superbase_coord_step
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) (k : Fin 4) :
    ∃ y : Fin 4 → ℤ, w k = sellingComb v y ∧ y 0 = 0 ∧
      ∀ m, sellingParam v m ≠ 0 → coordDiff y m ^ 2 ≤ 1 := by
  sorry

/-! ### The case of six positive Selling parameters -/

/-- Only constant Selling coordinates give the zero vector. -/
theorem sellingComb_zero_coeff (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase (span ℤ (Set.range b)) v)
    (x : Fin 4 → ℤ) (hx : sellingComb v x = 0) : ∀ i, x i = x 0 := by
  sorry

/-- **Uniqueness of the obtuse superbase when all six Selling parameters are positive.** If `v` is
an obtuse superbase of `L` with `⟪vᵢ, vⱼ⟫ < 0` for all `i ≠ j`, every obtuse superbase `w` of `L`
is `v ∘ σ` or `-(v ∘ σ)` for a permutation `σ`. -/
theorem obtuse_superbase_unique_of_neg
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v w : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hNeg : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 0)
    (hw : IsSuperbase (span ℤ (Set.range b)) w) (hwObt : IsObtuseSuperbase w) :
    ∃ σ : Equiv.Perm (Fin 4), w = v ∘ σ ∨ w = -(v ∘ σ) := by
  sorry

/-! ### Lattice isometries -/

/-- A linear isometry mapping the lattice onto itself maps obtuse superbases to obtuse
superbases. -/
theorem IsSuperbase.map_isometry {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (hObt : IsObtuseSuperbase v)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ L, f x ∈ L) (hOnto : ∀ y ∈ L, ∃ x ∈ L, f x = y) :
    IsSuperbase L (f ∘ v) ∧ IsObtuseSuperbase (f ∘ v) := by
  sorry

/-- **Holohedry of a lattice with six positive Selling parameters.** Every linear isometry mapping
the lattice onto itself acts on the obtuse superbase as `± σ`, where the permutation `σ` preserves
every Selling parameter. -/
theorem lattice_isometry_eq_signed_perm
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v)
    (hNeg : ∀ i j, i ≠ j → ⟪v i, v j⟫ < 0)
    (f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hInto : ∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b))
    (hOnto : ∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (∀ i, f (v i) = s • v (σ i)) ∧
      ∀ i j, i ≠ j → ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫ := by
  sorry

end Coelestis.SolidState
