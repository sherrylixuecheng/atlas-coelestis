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

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector

/-! ### 1. A causal automorphism in `1 + 2` dimensions -/

/-- `x ↦ 2 x + e₀` as a bijection. -/
noncomputable def dilate : Lorentz.Vector 2 ≃ Lorentz.Vector 2 where
  toFun x := (2 : ℝ) • x + basis (Sum.inl 0)
  invFun y := (1 / 2 : ℝ) • (y - basis (Sum.inl 0))
  left_inv x := by simp only [add_sub_cancel_right, smul_smul]; norm_num
  right_inv y := by simp only [smul_smul]; norm_num

theorem dilate_causal :
    ∀ x y, causallyFollows x y ↔ causallyFollows (dilate x) (dilate y) := by
  intro x y
  have h := causallyFollows_conformal_iff (c := 2) (by norm_num)
    (LorentzGroup.id_isOrthochronous (d := 2)) (basis (Sum.inl 0)) x y
  simp only [one_smul] at h
  exact h.symm

/-- The conclusion of `alexandrov_zeeman` for `dilate`, with `c = 2`, `Λ = 1`, `a = e₀`. -/
theorem dilate_form : ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 2, LorentzGroup.IsOrthochronous Λ ∧
    ∃ a : Lorentz.Vector 2, ∀ x, dilate x = c • (Λ • x) + a :=
  alexandrov_zeeman le_rfl dilate dilate_causal

/-! ### 2. Null separation from the order -/

theorem null_mem : (basis (Sum.inl 0) + basis (Sum.inr 0) : Lorentz.Vector 2) ∈
    futureLightConeBoundary 0 := by
  rw [mem_futureLightConeBoundary_iff, sub_zero, Minkowski.causallyFollows_iff_norm, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [basis_apply]
  · rw [minkowskiProduct_toCoord, Fin.sum_univ_two]
    simp [basis_apply]

theorem timelike_not_mem : (basis (Sum.inl 0) : Lorentz.Vector 2) ∉
    futureLightConeBoundary 0 := by
  rw [mem_futureLightConeBoundary_iff, sub_zero, minkowskiProduct_toCoord, Fin.sum_univ_two]
  simp [basis_apply]

/-- The causal diamond between `0` and `e₀` contains two causally unrelated points. -/
theorem diamond_not_chain : ¬ ∀ z ∈ causalDiamond 0 (basis (Sum.inl 0) : Lorentz.Vector 2),
    ∀ w ∈ causalDiamond 0 (basis (Sum.inl 0) : Lorentz.Vector 2),
      causallyFollows z w ∨ causallyFollows w z := fun h =>
  timelike_not_mem ((mem_futureLightConeBoundary_iff_chain (by norm_num) _ _).mpr
    ⟨by
      rw [Minkowski.causallyFollows_iff_norm, sub_zero]
      have : (basis (Sum.inl 0) : Lorentz.Vector 2).spatialPart = 0 := by ext i; simp [basis_apply]
      rw [this, norm_zero]; simp, h⟩)

/-! ### 3. A non-affine causal automorphism in `1 + 1` dimensions -/

/-- An increasing piecewise-linear bijection of `ℝ`. -/
noncomputable def φ (u : ℝ) : ℝ := if 0 ≤ u then 2 * u else u
/-- Its inverse. -/
noncomputable def ψ (u : ℝ) : ℝ := if 0 ≤ u then u / 2 else u

theorem ψ_φ (u : ℝ) : ψ (φ u) = u := by
  unfold φ ψ; split_ifs <;> linarith

theorem φ_ψ (u : ℝ) : φ (ψ u) = u := by
  unfold φ ψ; split_ifs <;> linarith

theorem φ_le_iff (a b : ℝ) : φ a ≤ φ b ↔ a ≤ b := by
  unfold φ; split_ifs <;> constructor <;> intro h <;> linarith

/-- Null coordinates `u = t + x`, `v = t − x` in `1 + 1` dimensions. -/
def nu (p : Lorentz.Vector 1) : ℝ := p (Sum.inl 0) + p (Sum.inr 0)
/-- See `nu`. -/
def nv (p : Lorentz.Vector 1) : ℝ := p (Sum.inl 0) - p (Sum.inr 0)

/-- The vector with null coordinates `(u, v)`. -/
noncomputable def ofNull (u v : ℝ) : Lorentz.Vector 1 := fun μ => Sum.elim (fun _ => (u + v) / 2) (fun _ => (u - v) / 2) μ

theorem ofNull_nu_nv (p : Lorentz.Vector 1) : ofNull (nu p) (nv p) = p := by
  funext μ
  rcases μ with i | i <;> rw [Subsingleton.elim i 0] <;> simp [ofNull, nu, nv]

theorem nu_ofNull (u v : ℝ) : nu (ofNull u v) = u := by simp [ofNull, nu]; ring
theorem nv_ofNull (u v : ℝ) : nv (ofNull u v) = v := by simp [ofNull, nv]; ring

/-- `(u, v) ↦ (φ u, v)` as a bijection of `1 + 1` Minkowski space. -/
noncomputable def bend : Lorentz.Vector 1 ≃ Lorentz.Vector 1 where
  toFun p := ofNull (φ (nu p)) (nv p)
  invFun p := ofNull (ψ (nu p)) (nv p)
  left_inv p := by simp only [nu_ofNull, nv_ofNull, ψ_φ, ofNull_nu_nv]
  right_inv p := by simp only [nu_ofNull, nv_ofNull, φ_ψ, ofNull_nu_nv]

/-- In `1 + 1` dimensions the causal order is the product order of the null coordinates. -/
theorem causallyFollows_iff_null (p q : Lorentz.Vector 1) :
    causallyFollows p q ↔ nu p ≤ nu q ∧ nv p ≤ nv q := by
  rw [Minkowski.causallyFollows_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  change |(q - p) (Sum.inr 0)| ≤ (q - p) (Sum.inl 0) ↔ _
  rw [apply_sub, apply_sub, abs_le]
  unfold nu nv
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem bend_causal : ∀ x y, causallyFollows x y ↔ causallyFollows (bend x) (bend y) := by
  intro x y
  rw [causallyFollows_iff_null, causallyFollows_iff_null]
  change _ ↔ nu (ofNull _ _) ≤ nu (ofNull _ _) ∧ nv (ofNull _ _) ≤ nv (ofNull _ _)
  rw [nu_ofNull, nu_ofNull, nv_ofNull, nv_ofNull, φ_le_iff]

/-- `bend` is not a dilation of a Lorentz transformation followed by a translation: an affine map
satisfies `f e + f (-e) = 2 f 0`, while `bend e + bend (-e) = e` and `bend 0 = 0` for the null
vector `e` with `(u, v) = (1, 0)`. -/
theorem bend_not_affine : ¬ ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 1, LorentzGroup.IsOrthochronous Λ ∧
    ∃ a : Lorentz.Vector 1, ∀ x, bend x = c • (Λ • x) + a := by
  rintro ⟨c, _, Λ, _, a, hf⟩
  set e := ofNull 1 0
  have hsum : bend e + bend (-e) = (2 : ℝ) • bend 0 := by
    rw [hf, hf, hf, Lorentz.Vector.smul_neg, Lorentz.Vector.smul_zero]
    generalize Λ • e = w
    module
  have he : bend e = ofNull 2 0 := by
    change ofNull (φ (nu e)) (nv e) = _
    rw [nu_ofNull, nv_ofNull]; norm_num [φ]
  have hne : bend (-e) = ofNull (-1) 0 := by
    change ofNull (φ (nu (-e))) (nv (-e)) = _
    have h1 : nu (-e) = -1 := by simp [nu, e, ofNull]; ring
    have h2 : nv (-e) = 0 := by simp [nv, e, ofNull]
    rw [h1, h2]; norm_num [φ]
  have h0 : bend 0 = 0 := by
    change ofNull (φ (nu 0)) (nv 0) = 0
    funext μ; rcases μ with i | i <;> simp [ofNull, nu, nv, φ]
  rw [he, hne, h0, _root_.smul_zero] at hsum
  have := congrFun hsum (Sum.inl 0)
  norm_num [ofNull] at this

/-- In `1 + 1` dimensions the conclusion of the Alexandrov–Zeeman theorem fails. -/
theorem zeeman_fails_in_two_dimensions : ∃ f : Lorentz.Vector 1 ≃ Lorentz.Vector 1,
    (∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 1, LorentzGroup.IsOrthochronous Λ ∧
        ∃ a : Lorentz.Vector 1, ∀ x, f x = c • (Λ • x) + a :=
  ⟨bend, bend_causal, bend_not_affine⟩

end Coelestis.SpecialRelativity.Test
