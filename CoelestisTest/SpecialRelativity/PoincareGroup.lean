import Coelestis.SpecialRelativity.PoincareGroup

/-!
# Tests for SR-08 · The Poincaré group as a semidirect product

1. **The definitions are not vacuous**: in `1 + 3` dimensions the translation `(a, 1)` lies in
   `translations 3`, while the point reflection `x ↦ p − x` (Lorentz part `−1`) does not, so the
   translation subgroup is proper; the projection sends `(a, Λ)` to `Λ`.
2. **Known answer for conjugation**: conjugating the translation by `a` with the point reflection
   (Lorentz part `−1`) gives the translation by `−a`.
3. **Known answer for the interval**: for any Poincaré element `g` and the events `x = 2 e₀`,
   `y = e₀` (unit time vector `e₀`), the transformed interval is `⟪e₀, e₀⟫ₘ = 1`.
-/

namespace Coelestis.SpecialRelativity.Test

open Lorentz.Vector

/-- Test 1: a pure translation lies in the translation subgroup. -/
example (a : SpaceTime 3) : (⟨a, 1⟩ : PoincareGroup 3) ∈ translations 3 :=
  (mem_translations_iff 3).mpr ⟨a, rfl⟩

/-- Test 1: the point reflection is not a translation, so `translations 3` is a proper subgroup. -/
example (p : SpaceTime 3) : PoincareGroup.pointReflection p ∉ translations 3 := by
  intro hp
  have hneg : (-1 : LorentzGroup 3) = 1 := hp
  have hfalse := PoincareGroup.not_isOrthochronous_pointReflection (d := 3) p
  apply hfalse
  change LorentzGroup.IsOrthochronous (-1 : LorentzGroup 3)
  rw [hneg]
  exact LorentzGroup.id_isOrthochronous

/-- Test 1: the projection reads off the Lorentz part. -/
example (a : SpaceTime 3) (Λ : LorentzGroup 3) : poincareToLorentz 3 ⟨a, Λ⟩ = Λ := rfl

/-- Test 2: conjugation by the point reflection turns the translation by `a` into that by `−a`. -/
example (p a : SpaceTime 3) :
    PoincareGroup.pointReflection p * ⟨a, 1⟩ * (PoincareGroup.pointReflection p)⁻¹ = ⟨-a, 1⟩ := by
  rw [conj_translation]
  change (⟨(-1 : LorentzGroup 3) • a, 1⟩ : PoincareGroup 3) = ⟨-a, 1⟩
  rw [Lorentz.Vector.neg_smul, one_smul]

/-- Test 3: the events `2 e₀` and `e₀` stay a unit timelike interval apart under any `g`. -/
example (g : PoincareGroup 3) :
    let e₀ : SpaceTime 3 := basis (Sum.inl 0)
    ⟪g • ((2 : ℝ) • e₀) - g • e₀, g • ((2 : ℝ) • e₀) - g • e₀⟫ₘ = 1 := by
  intro e₀
  rw [minkowski_interval_invariant]
  have hdiff : (2 : ℝ) • e₀ - e₀ = e₀ := by
    rw [two_smul]; abel
  rw [hdiff, minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0]
  simp [e₀, basis_apply]

end Coelestis.SpecialRelativity.Test
