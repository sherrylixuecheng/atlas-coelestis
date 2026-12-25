import CoelestisStatements.SolidState.SellingObtuseUniqueness

/-!
# Delone moves: non-uniqueness of the obtuse superbase at vanishing Selling parameters (SS-11)

**Theory.** For an obtuse superbase `v` of a lattice `L ⊆ ℝ³` (SS-31), the Selling move at a pair
`(i, j)` with vanishing Selling parameter `⟪vᵢ, vⱼ⟫ = 0` produces another obtuse superbase of `L`
(a *Delone move*); its Selling parameters are those of `v` with `p_{ip}` and `p_{iq}` exchanged
(`inner_sellingMove_cases`). This superbase is never `± v ∘ σ`. Together with SS-11.19 the
obtuse superbase of a lattice is unique up to permutation and sign exactly when all six Selling
parameters are nonzero.

**Setting.** As in `SellingReduction`: `L = span ℤ (Set.range b)` for a real basis `b` of
`EuclideanSpace ℝ (Fin 3)`.

**Not covered.** That every obtuse superbase arises from `v` by Delone moves, permutations and sign
(the explicit finite lists per zero pattern); holohedries of lattices with vanishing parameters;
Bravais types.

Catalogue id: SS-11 (partial). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- **Selling parameters after a Selling move.** For the move at `(i, j)` and the other two
indices `p`, `q`, the new inner products are `-⟪vᵢ, vⱼ⟫`, `⟪vᵢ, vⱼ⟫ + ⟪vᵢ, v_q⟫`,
`⟪vⱼ, v_p⟫ + ⟪vⱼ, vᵢ⟫` and `⟪v_p, v_q⟫ - ⟪vᵢ, vⱼ⟫`. -/
theorem inner_sellingMove_cases {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hSum : ∑ k, v k = 0)
    {i j p q : Fin 4} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    (hpq : p ≠ q) :
    ⟪sellingMove v i j i, sellingMove v i j j⟫ = -⟪v i, v j⟫ ∧
      ⟪sellingMove v i j i, sellingMove v i j p⟫ = ⟪v i, v j⟫ + ⟪v i, v q⟫ ∧
      ⟪sellingMove v i j j, sellingMove v i j p⟫ = ⟪v j, v p⟫ + ⟪v j, v i⟫ ∧
      ⟪sellingMove v i j p, sellingMove v i j q⟫ = ⟪v p, v q⟫ - ⟪v i, v j⟫ := by
  sorry

/-- **Delone move at a vanishing Selling parameter.** If `v` is an obtuse superbase with
`⟪vᵢ, vⱼ⟫ = 0`, the Selling move at `(i, j)` gives another obtuse superbase. -/
theorem IsObtuseSuperbase.sellingMove_of_inner_eq_zero {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ k, v k = 0) (hObt : IsObtuseSuperbase v) {i j : Fin 4} (hij : i ≠ j)
    (hZero : ⟪v i, v j⟫ = 0) : IsObtuseSuperbase (sellingMove v i j) := by
  sorry

/-- **Non-uniqueness at a vanishing parameter.** If `⟪vᵢ, vⱼ⟫ = 0` for an obtuse superbase `v`
of `L`, the Selling move at `(i, j)` is an obtuse superbase of `L` that is not `v ∘ σ` or
`-(v ∘ σ)` for any permutation `σ`. -/
theorem obtuse_superbase_not_unique_of_inner_eq_zero
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) {i j : Fin 4}
    (hij : i ≠ j) (hZero : ⟪v i, v j⟫ = 0) :
    IsSuperbase (span ℤ (Set.range b)) (sellingMove v i j) ∧
      IsObtuseSuperbase (sellingMove v i j) ∧
      ∀ σ : Equiv.Perm (Fin 4), sellingMove v i j ≠ v ∘ σ ∧ sellingMove v i j ≠ -(v ∘ σ) := by
  sorry

/-- **Uniqueness criterion.** An obtuse superbase of a lattice in `ℝ³` is unique up to permutation
and global sign if and only if all six of its Selling parameters are nonzero. -/
theorem obtuse_superbase_unique_iff
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    (∀ w, IsSuperbase (span ℤ (Set.range b)) w → IsObtuseSuperbase w →
        ∃ σ : Equiv.Perm (Fin 4), w = v ∘ σ ∨ w = -(v ∘ σ)) ↔
      ∀ i j, i ≠ j → ⟪v i, v j⟫ ≠ 0 := by
  sorry

end Coelestis.SolidState
