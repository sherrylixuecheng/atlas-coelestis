import Coelestis.Symmetry.IsotypicProjector
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.ConjFinite

/-!
# SY-22 · Character identities for a given complete family

**Theory.** For a finite group `G` and a complete list `χ_i` of the characters of its
pairwise non-isomorphic complex irreducible representations, of dimensions `d_i`:
the regular character decomposes as `∑_i d_i χ_i(g) = |G| δ_{g,1}`; hence `∑_i d_i² = |G|`;
column orthogonality `∑_i χ_i(g) conj χ_i(h) = |C_G(g)|` if `g` and `h` are conjugate and `0`
otherwise; and the number of irreducibles equals the number of conjugacy classes, so the
character table is square. Setting, assumptions and what is not covered: see the statement file
`CoelestisStatements/Symmetry/CharacterTable.lean`.

**Proof sketch.**
* Regular character (SY-22.1): apply SY-03.5 (`sum_isotypicProjector`, `∑_i P_{χ_i} = 1`) to the
  left-regular representation on functions `G → ℂ`, `(g · f)(x) = f(g⁻¹ x)`, at the delta function
  at `1`; evaluating at `x⁻¹` gives `∑_i (d_i/|G|) conj χ_i(x⁻¹) = δ_{x,1}`, and
  `conj χ(x⁻¹) = χ(x)` (`char_inv_eq_star`).
* Sum of squares (SY-22.2): SY-22.1 at `x = 1`, with `χ_i(1) = d_i`.
* Functional equation: for irreducible `σ`, `A = ∑_x σ(x g x⁻¹)` is an intertwiner, so a scalar `c`
  by Schur; traces give `c d = |G| χ(g)` and `d ∑_x χ(x g x⁻¹ h) = |G| χ(g) χ(h)`.
* Column orthogonality (SY-22.4): sum SY-22.1 at `x g x⁻¹ h⁻¹` over `x`; the left side becomes
  `|G| ∑_i χ_i(g) χ_i(h⁻¹)` by the functional equation and the right side `|G|` times the number of
  `x` with `x g x⁻¹ = h`, which is `|C_G(g)|` when `g ~ h` (translate by a fixed conjugator) and `0`
  otherwise.
* Counting (SY-22.3): with `X_{i,c} = χ_i(rep c)` on class representatives, row orthonormality
  (Mathlib's `Representation.char_orthonormal`) gives a right inverse of the `ι × G` character
  matrix, which factors through `X`, so `|ι| ≤ rank X ≤ #classes`; column orthogonality gives a
  left inverse of `X`, so `#classes ≤ rank X ≤ |ι|`.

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

theorem regularRep_apply (g : G) (f : G → ℂ) (x : G) : regularRep g f x = f (g⁻¹ * x) := rfl

open scoped Classical in
/-- `∑_x (if p x then c else 0) = c · #{x | p x}`. -/
theorem sum_ite_eq_mul_natCard (p : G → Prop) (c : ℂ) :
    ∑ x : G, (if p x then c else 0) = c * Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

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
  have hG : (Fintype.card G : ℂ) ≠ 0 := by simp
  have hsum := sum_isotypicProjector σ hDistinct hComplete (regularRep (G := G))
  have hx := congrFun (LinearMap.congr_fun hsum (fun y : G => if y = 1 then (1 : ℂ) else 0)) x⁻¹
  have hP : ∀ i, isotypicProjector (σ i) regularRep (fun y : G => if y = 1 then (1 : ℂ) else 0)
      x⁻¹ = ((finrank ℂ (Wι i) : ℂ) / Fintype.card G) *
        starRingEnd ℂ ((σ i).character x⁻¹) := by
    intro i
    simp only [isotypicProjector, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
      Finset.sum_apply, regularRep_apply, smul_eq_mul, inv_mul_eq_one, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hstar : ∀ i, starRingEnd ℂ ((σ i).character x⁻¹) = (σ i).character x := by
    intro i
    rw [← char_inv_eq_star, inv_inv]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.id_apply, hP, hstar,
    inv_eq_one] at hx
  calc ∑ i, (finrank ℂ (Wι i) : ℂ) * (σ i).character x
      = (Fintype.card G : ℂ) *
          ∑ i, ((finrank ℂ (Wι i) : ℂ) / Fintype.card G) * (σ i).character x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
    _ = if x = 1 then (Fintype.card G : ℂ) else 0 := by
        rw [hx]
        split_ifs <;> simp

/-- Functional equation of an irreducible character:
`d ∑_x χ(x g x⁻¹ h) = |G| χ(g) χ(h)`. -/
theorem finrank_mul_sum_char_conj_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G W) [σ.IsIrreducible] (g h : G) :
    (finrank ℂ W : ℂ) * ∑ x : G, σ.character (x * g * x⁻¹ * h) =
      Fintype.card G * σ.character g * σ.character h := by
  have hcomp : ∀ (a b : G) (v : W), σ a (σ b v) = σ (a * b) v := fun a b v => by
    rw [map_mul, Module.End.mul_apply]
  let A : W →ₗ[ℂ] W := ∑ x : G, σ (x * g * x⁻¹)
  have hA : ∀ (y : G) (v : W), A (σ y v) = σ y (A v) := by
    intro y v
    simp only [A, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun x => ?_
    simp only [Equiv.coe_mulLeft]
    rw [hcomp, hcomp, show y * (y⁻¹ * x * g * (y⁻¹ * x)⁻¹) = x * g * x⁻¹ * y by group]
  let f : IntertwiningMap σ σ := A.intertwiningMap_of_isIntertwiningMap σ σ hA
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := σ)).2 f
  have hAc : A = c • LinearMap.id := by
    ext v
    have := congrArg (fun φ : IntertwiningMap σ σ => φ v) hc
    simpa [f] using this.symm
  have htrA : LinearMap.trace ℂ W A = Fintype.card G * σ.character g := by
    have hterm : ∀ x : G, LinearMap.trace ℂ W (σ (x * g * x⁻¹)) = σ.character g :=
      fun x => σ.char_conj g x
    simp only [A, map_sum, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hAc, map_smul, LinearMap.trace_id, smul_eq_mul] at htrA
  have htrAh : LinearMap.trace ℂ W (A * σ h) = ∑ x : G, σ.character (x * g * x⁻¹ * h) := by
    simp only [A, Finset.sum_mul, map_sum, ← map_mul]
    rfl
  have hAh : A * σ h = c • σ h := by
    rw [hAc]
    ext v
    simp
  calc (finrank ℂ W : ℂ) * ∑ x : G, σ.character (x * g * x⁻¹ * h)
      = (finrank ℂ W : ℂ) * LinearMap.trace ℂ W (A * σ h) := by rw [htrAh]
    _ = (finrank ℂ W : ℂ) * (c * σ.character h) := by
        simp only [hAh, map_smul, smul_eq_mul]
        rfl
    _ = (c * finrank ℂ W) * σ.character h := by ring
    _ = Fintype.card G * σ.character g * σ.character h := by rw [htrA]

/-- Column orthogonality, counting form: `∑_i χ_i(g) conj χ_i(h)` is the number of `x` with
`x g x⁻¹ = h`. -/
theorem sum_char_mul_star_char_eq_natCard {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)))
    (g h : G) :
    ∑ i, (σ i).character g * starRingEnd ℂ ((σ i).character h) =
      Nat.card {x : G // x * g * x⁻¹ = h} := by
  classical
  have hG : (Fintype.card G : ℂ) ≠ 0 := by simp
  have hreg := sum_finrank_mul_char_eq σ hDistinct hComplete
  have hfun : ∀ i, (finrank ℂ (Wι i) : ℂ) * ∑ x : G, (σ i).character (x * g * x⁻¹ * h⁻¹) =
      Fintype.card G * (σ i).character g * (σ i).character h⁻¹ :=
    fun i => finrank_mul_sum_char_conj_mul (σ i) g h⁻¹
  have hcount : Nat.card {x : G // x * g * x⁻¹ * h⁻¹ = 1} = Nat.card {x : G // x * g * x⁻¹ = h} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => mul_inv_eq_one)
  apply mul_left_cancel₀ hG
  calc (Fintype.card G : ℂ) * ∑ i, (σ i).character g * starRingEnd ℂ ((σ i).character h)
      = ∑ i, (finrank ℂ (Wι i) : ℂ) * ∑ x : G, (σ i).character (x * g * x⁻¹ * h⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hfun i, char_inv_eq_star]
        ring
    _ = ∑ x : G, ∑ i, (finrank ℂ (Wι i) : ℂ) * (σ i).character (x * g * x⁻¹ * h⁻¹) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ x : G, (if x * g * x⁻¹ * h⁻¹ = 1 then (Fintype.card G : ℂ) else 0) := by
        simp only [hreg]
    _ = (Fintype.card G : ℂ) * Nat.card {x : G // x * g * x⁻¹ * h⁻¹ = 1} :=
        sum_ite_eq_mul_natCard _ _
    _ = (Fintype.card G : ℂ) * Nat.card {x : G // x * g * x⁻¹ = h} := by rw [hcount]

open scoped Classical in
/-- The number of conjugators `x` with `x g x⁻¹ = h` is `|C_G(g)|` if `g ~ h`, else `0`. -/
theorem natCard_conjugators (g h : G) :
    Nat.card {x : G // x * g * x⁻¹ = h} =
      if IsConj g h then Nat.card (Subgroup.centralizer {g}) else 0 := by
  split_ifs with hgh
  · obtain ⟨c, hc⟩ := isConj_iff.mp hgh
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft c⁻¹) fun x => ?_)
    simp only [Equiv.coe_mulLeft, Subgroup.mem_centralizer_singleton_iff]
    rw [← hc]
    constructor
    · intro h1
      show c⁻¹ * x * g = g * (c⁻¹ * x)
      calc c⁻¹ * x * g = c⁻¹ * (x * g * x⁻¹) * x := by group
        _ = c⁻¹ * (c * g * c⁻¹) * x := by rw [h1]
        _ = g * (c⁻¹ * x) := by group
    · intro h2
      have h2' : c⁻¹ * x * g = g * (c⁻¹ * x) := h2
      calc x * g * x⁻¹ = c * (c⁻¹ * x * g) * x⁻¹ := by group
        _ = c * (g * (c⁻¹ * x)) * x⁻¹ := by rw [h2']
        _ = c * g * c⁻¹ := by group
  · haveI : IsEmpty {x : G // x * g * x⁻¹ = h} :=
      ⟨fun ⟨x, hx⟩ => hgh (isConj_iff.mpr ⟨x, hx⟩)⟩
    exact Nat.card_of_isEmpty

/-- **SY-22.2 (sum of squares of dimensions).** For a complete family of pairwise non-isomorphic
irreducible complex representations of the finite group `G`, `∑_i (dim V_i)² = |G|`. -/
theorem sum_finrank_sq_eq_card {ι : Type*} [Fintype ι]
    {Wι : ι → Type*} [∀ i, AddCommGroup (Wι i)] [∀ i, Module ℂ (Wι i)]
    [∀ i, FiniteDimensional ℂ (Wι i)] (σ : ∀ i, Representation ℂ G (Wι i))
    [∀ i, (σ i).IsIrreducible] (hDistinct : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hComplete : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i))) :
    ∑ i, finrank ℂ (Wι i) ^ 2 = Fintype.card G := by
  have h1 := sum_finrank_mul_char_eq σ hDistinct hComplete 1
  simp only [Representation.char_one, eq_self_iff_true, if_true] at h1
  have h2 : ((∑ i, finrank ℂ (Wι i) ^ 2 : ℕ) : ℂ) = Fintype.card G := by
    push_cast
    simpa [sq] using h1
  exact_mod_cast h2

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
  classical
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  choose r hr using fun c : ConjClasses G => ConjClasses.exists_rep c
  have hconj : ∀ i (g : G), (σ i).character (r (ConjClasses.mk g)) = (σ i).character g := by
    intro i g
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g)))
    calc (σ i).character (r (ConjClasses.mk g))
        = (σ i).character (c * r (ConjClasses.mk g) * c⁻¹) :=
          ((σ i).char_conj (r (ConjClasses.mk g)) c).symm
      _ = (σ i).character g := by rw [hc]
  let X : Matrix ι (ConjClasses G) ℂ := Matrix.of fun i c => (σ i).character (r c)
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · let X' : Matrix ι G ℂ := Matrix.of fun i g => (σ i).character g
    let Z : Matrix G ι ℂ := Matrix.of fun g j => (Nat.card G : ℂ)⁻¹ * (σ j).character g⁻¹
    let S : Matrix (ConjClasses G) G ℂ :=
      Matrix.of fun c g => if ConjClasses.mk g = c then 1 else 0
    have hXZ : X' * Z = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ g, X' i g * Z g j =
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, (σ i).character g * (σ j).character g⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        simp only [X', Z, Matrix.of_apply]
        ring
      rw [hsum, Representation.char_orthonormal (σ i) (σ j)]
      by_cases hij : i = j
      · subst hij
        simp [show Nonempty ((σ i).Equiv (σ i)) from ⟨.refl _⟩]
      · have hne : ¬ Nonempty ((σ j).Equiv (σ i)) := fun hE => hij (hDistinct j i hE).symm
        simp [hne, hij]
    have hXS : X * S = X' := by
      ext i g
      simp only [Matrix.mul_apply, X, S, X', Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hconj i g
    calc Fintype.card ι = (X' * Z).rank := by rw [hXZ, Matrix.rank_one]
      _ ≤ X'.rank := Matrix.rank_mul_le_left _ _
      _ = (X * S).rank := by rw [hXS]
      _ ≤ X.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (ConjClasses G) := Matrix.rank_le_card_width _
  · let Y : Matrix (ConjClasses G) ι ℂ := Matrix.of fun c i =>
      (Nat.card {x : G // x * r c * x⁻¹ = r c} : ℂ)⁻¹ * starRingEnd ℂ ((σ i).character (r c))
    have hYX : Y * X = 1 := by
      ext c c'
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : ∑ i, Y c i * X i c' =
          (Nat.card {x : G // x * r c * x⁻¹ = r c} : ℂ)⁻¹ *
            ∑ i, (σ i).character (r c') * starRingEnd ℂ ((σ i).character (r c)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Y, X, Matrix.of_apply]
        ring
      rw [hsum, sum_char_mul_star_char_eq_natCard σ hDistinct hComplete]
      by_cases hcc : c = c'
      · subst hcc
        rw [if_pos rfl]
        have hpos : 0 < Nat.card {x : G // x * r c * x⁻¹ = r c} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨1, by simp⟩⟩, inferInstance⟩
        have hN : (Nat.card {x : G // x * r c * x⁻¹ = r c} : ℂ) ≠ 0 := by
          exact_mod_cast hpos.ne'
        exact inv_mul_cancel₀ hN
      · rw [if_neg hcc]
        have hzero : Nat.card {x : G // x * r c' * x⁻¹ = r c} = 0 := by
          haveI : IsEmpty {x : G // x * r c' * x⁻¹ = r c} := ⟨fun ⟨x, hx⟩ => hcc (by
            rw [← hr c, ← hr c']
            exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, hx⟩)).symm)⟩
          exact Nat.card_of_isEmpty
        rw [hzero, Nat.cast_zero, mul_zero]
    calc Fintype.card (ConjClasses G) = (Y * X).rank := by rw [hYX, Matrix.rank_one]
      _ ≤ X.rank := Matrix.rank_mul_le_right _ _
      _ ≤ Fintype.card ι := Matrix.rank_le_card_height _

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
  rw [sum_char_mul_star_char_eq_natCard σ hDistinct hComplete, natCard_conjugators]

end Coelestis.Symmetry
