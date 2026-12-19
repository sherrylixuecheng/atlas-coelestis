import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.ConjFinite

/-!
# SY-22 · Character identities for a given complete family (statement)

**Theory.** Let `G` be a finite group and `χ_i` (`i ∈ ι`) the characters of a complete list of
pairwise non-isomorphic irreducible complex representations of `G`, of dimensions `d_i`. Then

* the regular character decomposes: `∑_i d_i χ_i(g) = |G|` if `g = 1` and `0` otherwise;
* `∑_i d_i² = |G|` (Burnside);
* the number of irreducibles equals the number of conjugacy classes of `G`, so the character
  table is square;
* column orthogonality: `∑_i χ_i(g) conj χ_i(h) = |C_G(g)|` if `g` and `h` are conjugate, and `0`
  otherwise.

Together with row orthogonality (SY-02, Mathlib's `Representation.char_orthonormal`) this says the
irreducible characters form an orthonormal basis of the class functions.

**Setting and assumptions.**
* `G` is a finite group (`[Group G] [Fintype G]`) in universe `u`; scalars are complex numbers.
* Representations are Mathlib's `Representation ℂ G W`, characters `Representation.character`,
  irreducibility `Representation.IsIrreducible`, isomorphism `Representation.Equiv`; the
  centralizer is `Subgroup.centralizer {g}` and conjugacy `IsConj` / `ConjClasses`.
* The family `σ i` on spaces `Wι i` is indexed by a finite type `ι`, each finite-dimensional and
  irreducible, pairwise non-isomorphic (`hDistinct`), and complete (`hComplete`): every irreducible
  finite-dimensional representation on a space in universe `u` is isomorphic to some `σ i`. This is
  the same completeness hypothesis as SY-03.5; the universe `u` is that of `G`, which contains the
  regular representation.

**Reused definitions.** Mathlib: `Representation`, `Representation.character`,
`Representation.IsIrreducible`, `Representation.Equiv`, `Representation.char_orthonormal`,
`Subgroup.centralizer`, `ConjClasses`, `Matrix.rank`. Coelestis: SY-03 (`sum_isotypicProjector`,
`char_inv_eq_star`) in the proof.

**Not covered here.** The existence of a complete finite family of irreducibles is assumed, not
constructed (so no statement is made about the set of all isomorphism classes as a type); the
divisibility `d_i ∣ |G|`; an explicit basis-of-class-functions statement as a `Basis`; fields
other than `ℂ` (for example algebraically closed fields of characteristic not dividing `|G|`);
infinite or compact groups.

This file is a statement only: the proofs are `sorry` and it is never part of the default build. The
proofs live in `Coelestis/Symmetry/CharacterTable.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements.

Catalogue: SY-22 (propositions SY-22.1–SY-22.4).
-/
namespace Coelestis.Symmetry

open Module Representation

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- The left-regular representation of `G` on functions `G → ℂ`: `(g · f)(x) = f(g⁻¹ x)`. -/
noncomputable def regularRep : Representation ℂ G (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x => g⁻¹ * x)
  map_one' := by
    refine LinearMap.ext fun f => funext fun x => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun x => ?_
    simp [mul_assoc]

theorem regularRep_apply (g : G) (f : G → ℂ) (x : G) : regularRep g f x = f (g⁻¹ * x) := by
  sorry

open scoped Classical in
/-- Proof auxiliary · Constant indicator sum equals the constant times the subset cardinality. -/
theorem sum_ite_eq_mul_natCard (p : G → Prop) (c : ℂ) :
    ∑ x : G, (if p x then c else 0) = c * Nat.card {x // p x} := by
  sorry

open scoped Classical in
/-- **SY-22.1 (regular character).** For a complete family `σ i` of pairwise non-isomorphic
irreducible finite-dimensional complex representations, `∑_i d_i χ_i(x) = |G|` if `x = 1` and
`0` otherwise. -/
theorem sum_finrank_mul_char_eq {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (x : G) :
    ∑ i, (finrank ℂ (Wι i) : ℂ) * (σ i).character x =
      if x = 1 then (Fintype.card G : ℂ) else 0 := by
  sorry

/-- Formalization result · Conjugacy-average equation for an irreducible character. -/
theorem finrank_mul_sum_char_conj_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G W) [σ.IsIrreducible] (g h : G) :
    (finrank ℂ W : ℂ) * ∑ x : G, σ.character (x * g * x⁻¹ * h) =
      Fintype.card G * σ.character g * σ.character h := by
  sorry

/-- Character-table column inner product counts conjugators. -/
theorem sum_char_mul_star_char_eq_natCard {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (g h : G) :
    ∑ i, (σ i).character g * starRingEnd ℂ ((σ i).character h) =
      Nat.card {x : G // x * g * x⁻¹ = h} := by
  sorry

open scoped Classical in
/-- Formalization result · The number of conjugators equals the centralizer order in a common class. -/
theorem natCard_conjugators (g h : G) :
    Nat.card {x : G // x * g * x⁻¹ = h} =
      if IsConj g h then Nat.card (Subgroup.centralizer {g}) else 0 := by
  sorry

/-- **SY-22.2 (sum of squares of dimensions).** For a complete family of pairwise non-isomorphic
irreducible complex representations of the finite group `G`, `∑_i (dim V_i)² = |G|`. -/
theorem sum_finrank_sq_eq_card {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i))) :
    ∑ i, finrank ℂ (Wι i) ^ 2 = Fintype.card G := by
  sorry

/-- **SY-22.3 (the character table is square).** For a complete family of pairwise
non-isomorphic irreducible complex representations of the finite group `G`, the number of
irreducibles equals the number of conjugacy classes of `G`. -/
theorem card_irreducibles_eq_card_conjClasses {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i))) :
    Fintype.card ι = Nat.card (ConjClasses G) := by
  sorry

open scoped Classical in
/-- **SY-22.4 (column orthogonality).** For a complete family of pairwise non-isomorphic
irreducible complex representations of the finite group `G`,
`∑_i χ_i(g) conj χ_i(h) = |C_G(g)|` if `g` and `h` are conjugate, and `0` otherwise. -/
theorem sum_char_mul_star_char_eq_centralizer {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (g h : G) :
    ∑ i, (σ i).character g * starRingEnd ℂ ((σ i).character h) =
      ((if IsConj g h then Nat.card (Subgroup.centralizer {g}) else 0 : ℕ) : ℂ) := by
  sorry

end Coelestis.Symmetry
