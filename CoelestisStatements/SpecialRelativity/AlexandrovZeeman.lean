import PhyslibAlpha.Relativity.Poincare.Causality

/-!
# SR-12 · Alexandrov–Zeeman theorem: causal automorphisms of Minkowski space (statement)

**Theory.** A *causal automorphism* of Minkowski space is a bijection `f` such that `f` and `f⁻¹`
preserve the causal order: `x ≤ y ↔ f x ≤ f y`, where `x ≤ y` means that `y − x` is
future-pointing timelike or null (or zero). The Alexandrov–Zeeman theorem says that in spacetime
dimension at least three every causal automorphism is affine: a translation composed
with a positive dilation and an orthochronous Lorentz transformation. Nothing is assumed about
continuity or linearity of `f`; the conclusion is forced by the order alone.

**Setting.** Spacetime is Physlib's `Lorentz.Vector d`, `1 + d` dimensions with Minkowski product
`⟪·, ·⟫ₘ` of signature `(+, -, …, -)`. The causal order is Physlib's `causallyFollows x y`: `y − x`
lies in the closed future light cone (timelike or null with nonnegative time component; this
includes `y = x`). Lorentz transformations are Physlib's `LorentzGroup d`, acting by `Λ • x`, and
*orthochronous* is Physlib's `LorentzGroup.IsOrthochronous` (`Λ⁰₀ ≥ 0`). A causal automorphism is
an `Equiv` `f` with `∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)`.

**Statements.**
1. `alexandrov_zeeman`: for `d ≥ 2`, every causal automorphism has the form
   `f x = c • (Λ • x) + a` with `c > 0`, `Λ` orthochronous and `a` a vector.
2. `causallyFollows_conformal_iff`: conversely, every such map preserves the causal order in both
   directions (any `d`); `alexandrov_zeeman_iff` combines the two directions.
3. `linear_causal_automorphism_iff`: for `d ≥ 1`, a *linear* bijection is a causal automorphism iff
   it is a positive multiple of an orthochronous Lorentz transformation.
4. `mem_futureLightConeBoundary_iff_chain`: for `d ≥ 1`, `y` lies on the future light cone of `x`
   iff `x ≤ y` and the causal diamond `{z | x ≤ z ≤ y}` is totally ordered; so null separation is
   determined by the causal order.
5. `IsNullAuto.map_add`: for `d ≥ 2`, a bijection that preserves null separation
   `⟪y − x, y − x⟫ = 0` in both directions and fixes the origin is additive.

**Assumptions.** `2 ≤ d` (spatial dimension) for statements 1 and 5; `1 ≤ d` for 3 and 4. The
hypothesis `2 ≤ d` is necessary: in `1 + 1` dimensions `(u, v) ↦ (φ u, ψ v)` in null coordinates,
with `φ`, `ψ` any increasing bijections of `ℝ`, is a causal automorphism, usually not affine
(`CoelestisTest/SpecialRelativity/AlexandrovZeeman.lean` gives one).

**Not covered here.** Maps that preserve only the chronological (timelike) order, or only one
direction of the order, or that are defined on open subsets; Alexandrov's theorem for maps
preserving the light-cone relation without time orientation (the time-reversing case); curved
spacetimes; a topological statement or the identification of
the causal automorphism group with a semidirect product.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/AlexandrovZeeman.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-12.
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

variable {d : ℕ}

/-- Formalization result · SR-12.7. -/
theorem causallyFollows_zero_smul_of_nonneg {u : Lorentz.Vector d} (hu : causallyFollows 0 u)
    {s : ℝ} (hs : 0 ≤ s) : causallyFollows 0 (s • u) := by
  sorry

/-- Formalization result · SR-12.8. -/
theorem causallyFollows_zero_smul_iff_of_pos {c : ℝ} (hc : 0 < c) (u : Lorentz.Vector d) :
    causallyFollows 0 (c • u) ↔ causallyFollows 0 u := by
  sorry

/-- Formalization result · SR-12.9. -/
theorem exists_eq_smul_of_add_null {a b : Lorentz.Vector d} (ha : causallyFollows 0 a)
    (hb : causallyFollows 0 b) (hnull : ⟪a + b, a + b⟫ₘ = 0) : ∃ α : ℝ, a = α • (a + b) := by
  sorry

/-- A map `x ↦ c Λ x + a` with `c > 0` and `Λ` orthochronous preserves the causal order in both
directions. -/
theorem causallyFollows_conformal_iff {c : ℝ} (hc : 0 < c) {Λ : LorentzGroup d}
    (hΛ : LorentzGroup.IsOrthochronous Λ) (a x y : Lorentz.Vector d) :
    causallyFollows (c • (Λ • x) + a) (c • (Λ • y) + a) ↔ causallyFollows x y := by
  sorry

/-- `y` is on the future light cone of `x` iff `y` causally follows `x` and the causal diamond
between them is totally ordered (needs at least one spatial dimension). -/
theorem mem_futureLightConeBoundary_iff_chain (hd : 1 ≤ d) (x y : Lorentz.Vector d) :
    y ∈ futureLightConeBoundary x ↔ causallyFollows x y ∧
      ∀ z ∈ causalDiamond x y, ∀ w ∈ causalDiamond x y, causallyFollows z w ∨ causallyFollows w z := by
  sorry

/-- Scientific result · SR-12.10. -/
theorem mem_futureLightConeBoundary_iff_of_causal (hd : 1 ≤ d)
    (f : Lorentz.Vector d ≃ Lorentz.Vector d)
    (hf : ∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) (x y : Lorentz.Vector d) :
    y ∈ futureLightConeBoundary x ↔ f y ∈ futureLightConeBoundary (f x) := by
  sorry

/-- Proof auxiliary · SR-12.11. -/
theorem minkowskiProduct_smul_add_self (t : ℝ) (p q : Lorentz.Vector d) :
    ⟪t • p + q, t • p + q⟫ₘ = t ^ 2 * ⟪p, p⟫ₘ + 2 * t * ⟪p, q⟫ₘ + ⟪q, q⟫ₘ := by
  sorry

/-- A linear causal automorphism of Minkowski space (`d ≥ 1`) is a positive multiple of an
orthochronous Lorentz transformation. -/
theorem linear_causal_automorphism (hd : 1 ≤ d) (L : Lorentz.Vector d ≃ₗ[ℝ] Lorentz.Vector d)
    (hL : ∀ x y, causallyFollows x y ↔ causallyFollows (L x) (L y)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
      ∀ x, L x = c • (Λ • x) := by
  sorry

/-- Linear causal automorphisms are exactly the positive multiples of orthochronous Lorentz
transformations (`d ≥ 1`). -/
theorem linear_causal_automorphism_iff (hd : 1 ≤ d)
    (L : Lorentz.Vector d ≃ₗ[ℝ] Lorentz.Vector d) :
    (∀ x y, causallyFollows x y ↔ causallyFollows (L x) (L y)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
        ∀ x, L x = c • (Λ • x) := by
  sorry

/-- Two events are null separated (either time order, or equal): `⟪y - x, y - x⟫ = 0`. -/
def NullSep (x y : Lorentz.Vector d) : Prop := ⟪y - x, y - x⟫ₘ = 0

/-- Proof auxiliary · SR-12.12. -/
theorem minkowskiProduct_neg_self (w : Lorentz.Vector d) : ⟪-w, -w⟫ₘ = ⟪w, w⟫ₘ := by
  sorry

/-- Formalization result · SR-12.13. -/
theorem nullSep_iff (x y : Lorentz.Vector d) :
    NullSep x y ↔ y ∈ futureLightConeBoundary x ∨ x ∈ futureLightConeBoundary y := by
  sorry

/-- Scientific result · SR-12.14. -/
theorem nullSep_iff_of_causal (hd : 1 ≤ d) (f : Lorentz.Vector d ≃ Lorentz.Vector d)
    (hf : ∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) (x y : Lorentz.Vector d) :
    NullSep x y ↔ NullSep (f x) (f y) := by
  sorry

/-- Formalization result · SR-12.15. -/
theorem exists_eq_smul_of_null_of_inner_eq_zero {u v : Lorentz.Vector d} (hu : ⟪u, u⟫ₘ = 0)
    (hu0 : u ≠ 0) (hv : ⟪v, v⟫ₘ = 0) (huv : ⟪u, v⟫ₘ = 0) : ∃ r : ℝ, v = r • u := by
  sorry

/-- Formalization result · SR-12.16. -/
theorem exists_eq_smul_of_nullSep {x y z : Lorentz.Vector d} (hxy : NullSep x y)
    (hxz : NullSep x z) (hyz : NullSep y z) (hne : x ≠ y) : ∃ r : ℝ, z - x = r • (y - x) := by
  sorry

/-- Formalization result · SR-12.17. -/
theorem eq_zero_of_smul_add_smul {u v : Lorentz.Vector d} (hv : ⟪v, v⟫ₘ = 0) (huv : ⟪u, v⟫ₘ ≠ 0)
    {s t : ℝ} (h : s • u + t • v = 0) : s = 0 ∧ t = 0 := by
  sorry

/-- Formalization result · SR-12.18. -/
theorem exists_eq_smul_of_lines {p q k₁ k₂ : Lorentz.Vector d} (hk₁ : ⟪k₁, k₁⟫ₘ = 0)
    (hk₁0 : k₁ ≠ 0) (hk₂ : ⟪k₂, k₂⟫ₘ = 0) (hk₂0 : k₂ ≠ 0)
    (hdisj : ∀ s t : ℝ, p + s • k₁ ≠ q + t • k₂)
    (hrel : ∀ s : ℝ, ∃ t : ℝ, NullSep (p + s • k₁) (q + t • k₂)) : ∃ r : ℝ, k₂ = r • k₁ := by
  sorry

/-- Hypotheses on a bijection `h` of spacetime: it preserves null separation in both directions
and fixes the origin. -/
structure IsNullAuto (h : Lorentz.Vector d ≃ Lorentz.Vector d) : Prop where
  nullSep : ∀ x y, NullSep x y ↔ NullSep (h x) (h y)
  map_zero : h 0 = 0

def shiftAt (h : Lorentz.Vector d ≃ Lorentz.Vector d) (a : Lorentz.Vector d) :
    Lorentz.Vector d ≃ Lorentz.Vector d :=
  (Equiv.addLeft a).trans (h.trans (Equiv.subRight (h a)))

/-- Proof auxiliary · SR-12.19. -/
theorem shiftAt_apply (h : Lorentz.Vector d ≃ Lorentz.Vector d) (a x : Lorentz.Vector d) :
    shiftAt h a x = h (a + x) - h a := by
  sorry

/-- Formalization result · SR-12.20. -/
theorem IsNullAuto.exists_sub_eq_smul {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {u v : Lorentz.Vector d} (hu : ⟪u, u⟫ₘ = 0) (hv : ⟪v, v⟫ₘ = 0)
    (huv : ⟪u, v⟫ₘ ≠ 0) : ∃ r : ℝ, h (u + v) - h u = r • h v := by
  sorry

/-- Formalization result · SR-12.21. -/
theorem IsNullAuto.map_add_of_inner_ne_zero {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {u v : Lorentz.Vector d} (hu : ⟪u, u⟫ₘ = 0) (hv : ⟪v, v⟫ₘ = 0)
    (huv : ⟪u, v⟫ₘ ≠ 0) : h (u + v) = h u + h v := by
  sorry

/-- Proof auxiliary · SR-12.22. -/
theorem minkowskiProduct_basis_basis (μ ν : Fin 1 ⊕ Fin d) :
    ⟪basis μ, basis ν⟫ₘ = minkowskiMatrix μ ν := by
  sorry

/-- Proof auxiliary · SR-12.23. -/
theorem eq_zero_of_timeComponent_of_norm {v : Lorentz.Vector d} (ht : v.timeComponent = 0)
    (hs : ‖v.spatialPart‖ = 0) : v = 0 := by
  sorry

/-- Formalization result · SR-12.24. -/
theorem timeComponent_ne_zero_of_null {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ = 0) (hk0 : k ≠ 0) :
    k.timeComponent ≠ 0 := by
  sorry

/-- Formalization result · SR-12.25. -/
theorem exists_spatial_orthogonal (hd : 2 ≤ d) (k : Lorentz.Vector d) :
    ∃ n : Lorentz.Vector d, n.timeComponent = 0 ∧ ⟪n, k⟫ₘ = 0 ∧
      ⟪n, n⟫ₘ = -k.timeComponent ^ 2 := by
  sorry

-- Formalization result · SR-12.26.
set_option linter.unusedSimpArgs false in
/-- **Additivity along a null line.** For `d ≥ 2`, `h (s k + t k) = h (s k) + h (t k)` for null
`k`. With `k = k⁰ e₀ + κ`, `k̃ = 2 k⁰ e₀ - k` and a spatial `n ⊥ κ` with `⟪n, n⟫ = -(k⁰)²`, the
vector `t k + t k̃ = 2 t k⁰ e₀` is also the sum of the null vectors `t (k⁰ e₀ ± n)`, and all the
pairs involved have nonzero Minkowski product, so additivity on such pairs for `h` and for its
shift by `s k` gives the claim. -/
theorem IsNullAuto.map_smul_add_smul (hd : 2 ≤ d) {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {k : Lorentz.Vector d} (hk : ⟪k, k⟫ₘ = 0) (s t : ℝ) :
    h (s • k + t • k) = h (s • k) + h (t • k) := by
  sorry

/-- Formalization result · SR-12.27. -/
theorem IsNullAuto.map_add_of_null (hd : 2 ≤ d) {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) {w u : Lorentz.Vector d} (hw : ⟪w, w⟫ₘ = 0) (hu : ⟪u, u⟫ₘ = 0) :
    h (w + u) = h w + h u := by
  sorry

/-- Formalization result · SR-12.28. -/
theorem mem_closure_null (hd : 1 ≤ d) (x : Lorentz.Vector d) :
    x ∈ AddSubmonoid.closure {v : Lorentz.Vector d | ⟪v, v⟫ₘ = 0} := by
  sorry

/-- Formalization result · SR-12.29. -/
theorem map_add_null_right (hd : 2 ≤ d) (x : Lorentz.Vector d) :
    ∀ h : Lorentz.Vector d ≃ Lorentz.Vector d, IsNullAuto h →
      ∀ u : Lorentz.Vector d, ⟪u, u⟫ₘ = 0 → h (x + u) = h x + h u := by
  sorry

/-- **Additivity.** For `d ≥ 2`, a bijection preserving null separation and fixing the origin is
additive. -/
theorem IsNullAuto.map_add (hd : 2 ≤ d) {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hh : IsNullAuto h) (x y : Lorentz.Vector d) : h (x + y) = h x + h y := by
  sorry

/-- Formalization result · SR-12.30. -/
theorem causallyFollows_zero_of_approx {z X : Lorentz.Vector d}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ ε ∧ causallyFollows 0 (z + δ • X)) :
    causallyFollows 0 z := by
  sorry

/-- Formalization result · SR-12.31. -/
theorem eq_zero_of_causallyFollows_zero_neg {y : Lorentz.Vector d} (hy : causallyFollows 0 y)
    (hny : causallyFollows 0 (-y)) : y = 0 := by
  sorry

/-- Formalization result · SR-12.32. -/
theorem map_smul_of_causal {h : Lorentz.Vector d ≃ Lorentz.Vector d}
    (hord : ∀ x y, causallyFollows x y ↔ causallyFollows (h x) (h y))
    (hadd : ∀ x y, h (x + y) = h x + h y) (c : ℝ) (x : Lorentz.Vector d) :
    h (c • x) = c • h x := by
  sorry

/-- **Alexandrov–Zeeman theorem.** In `1 + d` dimensions with `d ≥ 2`, every bijection `f` of
Minkowski space such that `f` and `f⁻¹` preserve the causal order has the form
`f x = c Λ x + a` with `c > 0`, `Λ` an orthochronous Lorentz transformation and `a` a
translation. -/
theorem alexandrov_zeeman (hd : 2 ≤ d) (f : Lorentz.Vector d ≃ Lorentz.Vector d)
    (hf : ∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
      ∃ a : Lorentz.Vector d, ∀ x, f x = c • (Λ • x) + a := by
  sorry

/-- **Alexandrov–Zeeman theorem, both directions.** For `d ≥ 2`, a bijection of Minkowski space
is a causal automorphism iff it is a positive dilation of an orthochronous Lorentz
transformation followed by a translation. -/
theorem alexandrov_zeeman_iff (hd : 2 ≤ d) (f : Lorentz.Vector d ≃ Lorentz.Vector d) :
    (∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup d, LorentzGroup.IsOrthochronous Λ ∧
        ∃ a : Lorentz.Vector d, ∀ x, f x = c • (Λ • x) + a := by
  sorry

theorem mem_futureLightConeBoundary_iff (x y : Lorentz.Vector d) :
    y ∈ futureLightConeBoundary x ↔ causallyFollows x y ∧ ⟪y - x, y - x⟫ₘ = 0 := by
  sorry

theorem nullSep_comm {x y : Lorentz.Vector d} : NullSep x y ↔ NullSep y x := by
  sorry

theorem IsNullAuto.shift {h : Lorentz.Vector d ≃ Lorentz.Vector d} (hh : IsNullAuto h)
    (a : Lorentz.Vector d) : IsNullAuto (shiftAt h a) where
  nullSep x y := by sorry
  map_zero := by sorry

/-- In `1 + 1` dimensions the conclusion of the Alexandrov–Zeeman theorem fails. -/
theorem zeeman_fails_in_two_dimensions : ∃ f : Lorentz.Vector 1 ≃ Lorentz.Vector 1,
    (∀ x y, causallyFollows x y ↔ causallyFollows (f x) (f y)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup 1, LorentzGroup.IsOrthochronous Λ ∧
        ∃ a : Lorentz.Vector 1, ∀ x, f x = c • (Λ • x) + a := by
  sorry

end Coelestis.SpecialRelativity
