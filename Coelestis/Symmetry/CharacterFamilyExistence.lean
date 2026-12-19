import Coelestis.Symmetry.CharacterTable
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# SY-21 · Existence and completeness of the complex character table

For any finite group, choose an irreducible representation for each complex irreducible
character. Mathlib's character orthogonality gives linear functionals taking value one on
their own character and zero on the others. The characters are therefore linearly independent
in the finite-dimensional space of complex-valued functions on the group, so there are only
finitely many of them. The same orthogonality relation shows that irreducibles with equal
characters are equivalent. Apply the conditional character-table identities to the resulting
complete family. Completeness quantifies over representation spaces in the universe of the
group. The construction is noncomputable and concerns finite groups over the complex numbers.
-/
namespace Coelestis.Symmetry

open Module Representation

universe u

/-- A finite-dimensional irreducible complex representation on a space in the universe of `G`. -/
structure IrreducibleComplexRep (G : Type u) [Group G] where
  space : Type u
  [addCommGroup : AddCommGroup space]
  [complexModule : Module ℂ space]
  [finiteDimensional : FiniteDimensional ℂ space]
  ρ : Representation ℂ G space
  [irreducible : ρ.IsIrreducible]

attribute [instance] IrreducibleComplexRep.addCommGroup IrreducibleComplexRep.complexModule
  IrreducibleComplexRep.finiteDimensional IrreducibleComplexRep.irreducible

variable {G : Type u} [Group G] [Fintype G]

/-- Every finite group has a finite family of pairwise non-isomorphic irreducible complex
representations containing one representative of each isomorphism class. -/
theorem exists_complete_character_family :
    ∃ (ι : Type u) (_ : Fintype ι) (σ : ι → IrreducibleComplexRep G),
      (∀ i j, Nonempty ((σ i).ρ.Equiv (σ j).ρ) → i = j) ∧
      (∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i).ρ)) := by
  classical
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simp [Nat.card_eq_fintype_card])
  let ι := {χ : G → ℂ // ∃ V : IrreducibleComplexRep G, V.ρ.character = χ}
  let σ (i : ι) : IrreducibleComplexRep G := Classical.choose i.property
  have hχ (i : ι) : (σ i).ρ.character = i.val := Classical.choose_spec i.property
  have hDistinct (i j : ι) (he : Nonempty ((σ i).ρ.Equiv (σ j).ρ)) : i = j := by
    obtain ⟨e⟩ := he
    exact Subtype.ext ((hχ i).symm.trans ((Representation.char_iso e).trans (hχ j)))
  let pairing (j : ι) : (G → ℂ) →ₗ[ℂ] ℂ :=
    (Nat.card G : ℂ)⁻¹ •
      ∑ g : G, (LinearMap.mulRight ℂ ((σ j).ρ.character g⁻¹)).comp (LinearMap.proj g)
  have hPairing (i j : ι) : pairing j i.val = if i = j then 1 else 0 := by
    simp only [pairing, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.mulRight_apply, smul_eq_mul, ← hχ i]
    rw [Representation.char_orthonormal (σ i).ρ (σ j).ρ]
    by_cases hij : i = j
    · subst j
      simp [show Nonempty ((σ i).ρ.Equiv (σ i).ρ) from ⟨Representation.Equiv.refl _⟩]
    · have hne : ¬ Nonempty ((σ j).ρ.Equiv (σ i).ρ) := fun e => hij (hDistinct j i e).symm
      simp [hne, hij]
  have hIndependent : LinearIndependent ℂ (fun i : ι => i.val) := by
    rw [linearIndependent_iff']
    intro s c hs j hj
    have h := congrArg (pairing j) hs
    simpa only [map_sum, map_smul, hPairing, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', hj, if_true, map_zero] using h
  letI : Finite ι := hIndependent.finite
  refine ⟨ι, Fintype.ofFinite ι, σ, hDistinct, ?_⟩
  intro U _ _ _ τ hτ
  letI : τ.IsIrreducible := hτ
  let V : IrreducibleComplexRep G := { space := U, ρ := τ }
  let i : ι := ⟨τ.character, V, rfl⟩
  refine ⟨i, ?_⟩
  have hSame : (σ i).ρ.character = τ.character := hχ i
  have hOrth := Representation.char_orthonormal (σ i).ρ τ
  have hSelf := Representation.char_orthonormal τ τ
  rw [if_pos (show Nonempty (τ.Equiv τ) from ⟨Representation.Equiv.refl _⟩)] at hSelf
  rw [hSame, hSelf] at hOrth
  by_contra h
  rw [if_neg h] at hOrth
  simpa using hOrth

open scoped Classical in
/-- Every finite group has a complete complex character table. The finite family has
one irreducible per isomorphism class and satisfies the regular-character identity,
the sum of squares of degrees, the conjugacy-class count, and column orthogonality.
Every class function expands in the same irreducible characters. -/
theorem exists_complete_character_table :
    ∃ (ι : Type u) (_ : Fintype ι) (σ : ι → IrreducibleComplexRep G),
      (∀ i j, Nonempty ((σ i).ρ.Equiv (σ j).ρ) → i = j) ∧
      (∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
        (τ : Representation ℂ G U), τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i).ρ)) ∧
      (∀ g : G, ∑ i, (finrank ℂ (σ i).space : ℂ) * (σ i).ρ.character g =
        if g = 1 then (Fintype.card G : ℂ) else 0) ∧
      (∑ i, finrank ℂ (σ i).space ^ 2 = Fintype.card G) ∧
      (Fintype.card ι = Nat.card (ConjClasses G)) ∧
      (∀ g h : G, ∑ i, (σ i).ρ.character g * starRingEnd ℂ ((σ i).ρ.character h) =
        ((if IsConj g h then Nat.card (Subgroup.centralizer {g}) else 0 : ℕ) : ℂ)) ∧
      (∀ (r : ConjClasses G → G) (_ : ∀ c, ConjClasses.mk (r c) = c)
        (f : ConjClasses G → ℂ) (c' : ConjClasses G),
        ∑ i, (∑ c : ConjClasses G,
            (f c / (Nat.card (Subgroup.centralizer {r c}) : ℂ)) *
              starRingEnd ℂ ((σ i).ρ.character (r c))) * (σ i).ρ.character (r c') = f c') := by
  obtain ⟨ι, hι, σ, hDistinct, hComplete⟩ := exists_complete_character_family (G := G)
  letI : Fintype ι := hι
  let ρ := fun i => (σ i).ρ
  have hColumn := sum_char_mul_star_char_eq_centralizer ρ hDistinct hComplete
  refine ⟨ι, hι, σ, hDistinct, hComplete, sum_finrank_mul_char_eq ρ hDistinct hComplete,
    sum_finrank_sq_eq_card ρ hDistinct hComplete,
    card_irreducibles_eq_card_conjClasses ρ hDistinct hComplete, hColumn, ?_⟩
  intro r hr f c'
  let d (c : ConjClasses G) : ℂ := Nat.card (Subgroup.centralizer {r c})
  change (∑ i, (∑ c : ConjClasses G, (f c / d c) * starRingEnd ℂ ((ρ i).character (r c))) *
    (ρ i).character (r c')) = f c'
  calc
    _ = ∑ c : ConjClasses G, (f c / d c) *
        ∑ i, (ρ i).character (r c') * starRingEnd ℂ ((ρ i).character (r c)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = ∑ c : ConjClasses G, if c = c' then f c else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hColumn]
      by_cases hc : c = c'
      · subst c
        have hConj : IsConj (r c') (r c') := isConj_iff.mpr ⟨1, by simp⟩
        have hd : d c' ≠ 0 := by
          have hp : 0 < Nat.card (Subgroup.centralizer {r c'}) := Nat.card_pos
          change (Nat.card (Subgroup.centralizer {r c'}) : ℂ) ≠ 0
          exact_mod_cast hp.ne'
        rw [if_pos hConj, if_pos rfl]
        change f c' / d c' * d c' = f c'
        exact div_mul_cancel₀ _ hd
      · have hNotConj : ¬ IsConj (r c') (r c) := fun h =>
          hc ((hr c).symm.trans ((ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm.trans (hr c')))
        rw [if_neg hNotConj, if_neg hc, Nat.cast_zero, mul_zero]
    _ = f c' := by simp

end Coelestis.Symmetry
