import PhyslibAlpha.Relativity.Poincare.Causality
import Mathlib.GroupTheory.SemidirectProduct

/-!
# SR-08 · The Poincaré group as a semidirect product (proof)

Proofs of the statements in `CoelestisStatements/SpecialRelativity/PoincareGroup.lean`, under the
same names. Catalogue id SR-08. The group `PoincareGroup d`, its action on spacetime and the
product formulas are Physlib's (`PhyslibAlpha/Relativity/Poincare/Basic.lean`); this file adds the
normal subgroup of translations, the projection to the Lorentz group, the quotient, the
semidirect-product isomorphism, and the invariance of the interval.

**Proof sketch.** The Lorentz part of `g n g⁻¹` is `Λ · 1 · Λ⁻¹ = 1`, so the translations are
normal; the translation part of `g (a, 1) g⁻¹` is `b + Λ a − Λ Λ⁻¹ b = Λ a`. The projection
`(a, Λ) ↦ Λ` is a homomorphism by `lorentz_mul`, surjective because `(0, Λ) ↦ Λ`, and its kernel
is the translations by definition, so Mathlib's `quotientKerEquivOfSurjective` gives the quotient.
The map `(a, Λ) ↦ (ofAdd a, Λ)` is a bijection to Mathlib's semidirect product whose
multiplicativity holds by definition. Finally `g•x − g•y = Λ (x − y)` (Physlib's
`smul_sub_smul`), and Lorentz transformations preserve the Minkowski product
(`minkowskiProduct_invariant`).
-/

namespace Coelestis.SpecialRelativity

open Lorentz.Vector

variable (d : ℕ)

/-- The projection `(a, Λ) ↦ Λ` of the Poincaré group onto the Lorentz group, a group homomorphism
because the Lorentz part of a product is the product of the Lorentz parts (Physlib's
`PoincareGroup.lorentz_mul`). -/
noncomputable def poincareToLorentz : PoincareGroup d →* LorentzGroup d where
  toFun g := g.lorentz
  map_one' := rfl
  map_mul' g h := PoincareGroup.lorentz_mul g h

/-- The subgroup of pure translations `(a, 1)`: the elements whose Lorentz part is the identity. -/
def translations : Subgroup (PoincareGroup d) where
  carrier := {g | g.lorentz = 1}
  mul_mem' {g h} hg hh := by
    have hg' : g.lorentz = 1 := hg
    have hh' : h.lorentz = 1 := hh
    change g.lorentz * h.lorentz = 1
    rw [hg', hh', one_mul]
  one_mem' := rfl
  inv_mem' {g} hg := by
    have hg' : g.lorentz = 1 := hg
    change g.lorentz⁻¹ = 1
    rw [hg', inv_one]

/-- The Lorentz group acting by automorphisms on the translation group, written multiplicatively
(`Multiplicative (SpaceTime d)`) as Mathlib's `SemidirectProduct` requires: `Λ ↦ (a ↦ Λ a)`. -/
noncomputable def lorentzMulAut : LorentzGroup d →* MulAut (Multiplicative (SpaceTime d)) where
  toFun Λ := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (SpaceTime d) Λ)
  map_one' := MulEquiv.ext fun x =>
    congrArg Multiplicative.ofAdd (one_smul (LorentzGroup d) x.toAdd)
  map_mul' Λ Λ' := MulEquiv.ext fun x => congrArg Multiplicative.ofAdd (mul_smul Λ Λ' x.toAdd)

/-- An element is a translation exactly when it has the form `(a, 1)`. -/
theorem mem_translations_iff {g : PoincareGroup d} :
    g ∈ translations d ↔ ∃ a : SpaceTime d, g = ⟨a, 1⟩ := by
  constructor
  · intro hg
    exact ⟨g.translation, PoincareGroup.ext rfl hg⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- **The translations form a normal subgroup** of the Poincaré group. -/
theorem translations_normal : (translations d).Normal := by
  constructor
  intro n hn g
  have hn' : n.lorentz = 1 := hn
  change (g * n * g⁻¹).lorentz = 1
  rw [PoincareGroup.lorentz_mul, PoincareGroup.lorentz_mul, PoincareGroup.lorentz_inv,
    hn', mul_one, mul_inv_cancel]

/-- Conjugating the translation by `a` with `g = (b, Λ)` gives the translation by `Λ a`. -/
theorem conj_translation (g : PoincareGroup d) (a : SpaceTime d) :
    g * ⟨a, 1⟩ * g⁻¹ = ⟨g.lorentz • a, 1⟩ := by
  apply PoincareGroup.ext
  · rw [PoincareGroup.translation_mul, PoincareGroup.translation_mul, PoincareGroup.lorentz_mul,
      PoincareGroup.translation_inv]
    change g.translation + g.lorentz • a + (g.lorentz * 1) • -(g.lorentz⁻¹ • g.translation) = _
    rw [mul_one, Lorentz.Vector.smul_neg, smul_inv_smul]
    abel
  · rw [PoincareGroup.lorentz_mul, PoincareGroup.lorentz_mul, PoincareGroup.lorentz_inv]
    change g.lorentz * 1 * g.lorentz⁻¹ = 1
    rw [mul_one, mul_inv_cancel]

/-- The projection onto the Lorentz group is surjective. -/
theorem poincareToLorentz_surjective : Function.Surjective (poincareToLorentz d) :=
  fun Λ => ⟨⟨0, Λ⟩, rfl⟩

/-- The kernel of the projection onto the Lorentz group is the translation subgroup. -/
theorem ker_poincareToLorentz : (poincareToLorentz d).ker = translations d := by
  ext g
  rfl

/-- **The quotient by the translations is the Lorentz group**: the quotient of the Poincaré group
by the kernel of `poincareToLorentz` (which is `translations d`, `ker_poincareToLorentz`) is
isomorphic to the Lorentz group. -/
theorem quotient_translations_equiv_lorentz :
    Nonempty (PoincareGroup d ⧸ (poincareToLorentz d).ker ≃* LorentzGroup d) :=
  ⟨QuotientGroup.quotientKerEquivOfSurjective _ (poincareToLorentz_surjective d)⟩

/-- **The Poincaré group is the semidirect product** `ℝ^{1,d} ⋊ O(1,d)` of the translations by the
Lorentz group acting on them, with product `(a₁, Λ₁)(a₂, Λ₂) = (a₁ + Λ₁ a₂, Λ₁ Λ₂)`. -/
theorem poincare_equiv_semidirectProduct :
    Nonempty (PoincareGroup d ≃*
      Multiplicative (SpaceTime d) ⋊[lorentzMulAut d] LorentzGroup d) :=
  ⟨{ toFun := fun g => ⟨Multiplicative.ofAdd g.translation, g.lorentz⟩
     invFun := fun p => ⟨p.left.toAdd, p.right⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun _ _ => rfl }⟩

/-- **The Poincaré action preserves the interval**: for `x ↦ Λ x + a`, the Minkowski square of the
difference of two events is unchanged, `⟪g•x − g•y, g•x − g•y⟫ₘ = ⟪x − y, x − y⟫ₘ`. -/
theorem minkowski_interval_invariant (g : PoincareGroup d) (x y : SpaceTime d) :
    ⟪g • x - g • y, g • x - g • y⟫ₘ = ⟪x - y, x - y⟫ₘ := by
  rw [PoincareGroup.smul_sub_smul, minkowskiProduct_invariant]

end Coelestis.SpecialRelativity
