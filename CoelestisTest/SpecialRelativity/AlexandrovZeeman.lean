import Coelestis.SpecialRelativity.AlexandrovZeeman

/-!
# Tests for SR-12 · Alexandrov–Zeeman theorem

1. **The hypotheses can hold together**: in `1 + 2` dimensions the map `x ↦ 2 x + e₀` is a
   bijection preserving the causal order in both directions, so `alexandrov_zeeman` applies to a
   genuine causal automorphism.
2. **Known answers** for the order-theoretic description of null separation: `e₀ + e₁` lies on the
   future light cone of `0` and `e₀` does not, so the causal diamond between `0` and `e₀` is not
   totally ordered.
3. **The hypothesis `2 ≤ d` is needed**: in `1 + 1` dimensions, with null coordinates
   `u = t + x`, `v = t − x`, the map `(u, v) ↦ (φ u, v)` with `φ u = 2u` for `u ≥ 0` and
   `φ u = u` for `u < 0` is a causal automorphism that is not of the form `c Λ x + a`.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector

/-! ### 1. A causal automorphism in `1 + 2` dimensions -/

/-- `x ↦ 2 x + e₀` as a bijection. -/
private noncomputable def dilate : Lorentz.Vector 2 ≃ Lorentz.Vector 2 where
  toFun x := (2 : ℝ) • x + basis (Sum.inl 0)
  invFun y := (1 / 2 : ℝ) • (y - basis (Sum.inl 0))
  left_inv x := by simp only [add_sub_cancel_right, smul_smul]; norm_num
  right_inv y := by simp only [smul_smul]; norm_num

private theorem dilate_causal :
    ∀ x y, causallyFollows x y ↔ causallyFollows (dilate x) (dilate y) := by
  intro x y
  have h := causallyFollows_conformal_iff (c := 2) (by norm_num)
    (LorentzGroup.id_isOrthochronous (d := 2)) (basis (Sum.inl 0)) x y
  simp only [one_smul] at h
  exact h.symm

/-- The conclusion of `alexandrov_zeeman` for `dilate`, with `c = 2`, `Λ = 1`, `a = e₀`. -/
private theorem dilate_form : ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 2, LorentzGroup.IsOrthochronous Λ ∧
    ∃ a : Lorentz.Vector 2, ∀ x, dilate x = c • (Λ • x) + a :=
  alexandrov_zeeman le_rfl dilate dilate_causal

/-! ### 2. Null separation from the order -/

private theorem null_mem : (basis (Sum.inl 0) + basis (Sum.inr 0) : Lorentz.Vector 2) ∈
    futureLightConeBoundary 0 := by
  rw [mem_futureLightConeBoundary_iff, sub_zero, Minkowski.causallyFollows_iff_norm, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [basis_apply]
  · rw [minkowskiProduct_toCoord, Fin.sum_univ_two]
    simp [basis_apply]

private theorem timelike_not_mem : (basis (Sum.inl 0) : Lorentz.Vector 2) ∉
    futureLightConeBoundary 0 := by
  rw [mem_futureLightConeBoundary_iff, sub_zero, minkowskiProduct_toCoord, Fin.sum_univ_two]
  simp [basis_apply]

/-- The causal diamond between `0` and `e₀` contains two causally unrelated points. -/
private theorem diamond_not_chain : ¬ ∀ z ∈ causalDiamond 0 (basis (Sum.inl 0) : Lorentz.Vector 2),
    ∀ w ∈ causalDiamond 0 (basis (Sum.inl 0) : Lorentz.Vector 2),
      causallyFollows z w ∨ causallyFollows w z := fun h =>
  timelike_not_mem ((mem_futureLightConeBoundary_iff_chain (by norm_num) _ _).mpr
    ⟨by
      rw [Minkowski.causallyFollows_iff_norm, sub_zero]
      have : (basis (Sum.inl 0) : Lorentz.Vector 2).spatialPart = 0 := by ext i; simp [basis_apply]
      rw [this, norm_zero]; simp, h⟩)

/-- Known answer for `NullSep`: `0` and `e₀ + e₁` are null-separated, in either order. -/
example : NullSep (0 : Lorentz.Vector 2) (basis (Sum.inl 0) + basis (Sum.inr 0)) ∧
    NullSep (basis (Sum.inl 0) + basis (Sum.inr 0) : Lorentz.Vector 2) 0 :=
  ⟨(nullSep_iff _ _).mpr (Or.inl null_mem), nullSep_comm.mp ((nullSep_iff _ _).mpr (Or.inl null_mem))⟩

/-- The dimension hypothesis excludes a genuine causal-order counterexample. -/
example : ∃ f : Lorentz.Vector 1 ≃ Lorentz.Vector 1,
    (∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 1, LorentzGroup.IsOrthochronous Λ ∧
        ∃ a : Lorentz.Vector 1, ∀ x, f x = c • (Λ • x) + a :=
  zeeman_fails_in_two_dimensions

end Coelestis.SpecialRelativity.Test
