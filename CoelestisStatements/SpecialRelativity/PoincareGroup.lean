import PhyslibAlpha.Relativity.Poincare.Causality
import Mathlib.GroupTheory.SemidirectProduct

/-!
# SR-08 · The Poincaré group as a semidirect product (statement)

**Theory.** The Poincaré (inhomogeneous Lorentz) group consists of pairs `(a, Λ)` of a spacetime
translation `a` and a Lorentz transformation `Λ ∈ O(1,d)`, with product
`(a₁, Λ₁)(a₂, Λ₂) = (a₁ + Λ₁ a₂, Λ₁ Λ₂)`. It acts on Minkowski spacetime by `x ↦ Λ x + a`. The
translations `(a, 1)` form a normal subgroup, conjugation by `(b, Λ)` sends the translation by `a`
to the translation by `Λ a`, the projection `(a, Λ) ↦ Λ` is a surjective homomorphism onto the
Lorentz group with kernel the translations, so the quotient is the Lorentz group, and the whole
group is the semidirect product `ℝ^{1,d} ⋊ O(1,d)`. The action preserves the Minkowski interval
between two events.

**Setting.** Physlib's `PoincareGroup d` (`PhyslibAlpha/Relativity/Poincare/Basic.lean`): a
structure with fields `translation : SpaceTime d` and `lorentz : LorentzGroup d`, its group
instance with the product above, and its `MulAction` on `SpaceTime d` with
`g • x = g.lorentz • x + g.translation` (`PoincareGroup.smul_def`). `LorentzGroup d` is the full
Lorentz group `O(1,d)` of `(1 + d) × (1 + d)` real matrices preserving the Minkowski metric of
signature `(+, -, …, -)`, and `⟪·, ·⟫ₘ` is Physlib's Minkowski product. The group, the action, and
the formulas `translation_mul`, `lorentz_mul`, `translation_inv`, `lorentz_inv`, `smul_def`,
`smul_sub_smul` and `minkowskiProduct_invariant` come from Physlib and are not restated. For the
semidirect product, the translation group is written multiplicatively (`Multiplicative`), as
Mathlib's `SemidirectProduct` requires, and the Lorentz group acts on it through
`lorentzMulAut d`.

**Assumptions.** None beyond the setting: every result holds for every spatial dimension `d`
and every group element.

**Not covered here.** The Poincaré Lie algebra and its commutation relations; the restricted
(proper orthochronous) subgroup and its connected components; topology and Lie-group structure;
unitary representations and Wigner's classification by mass and spin; the converse statement that
every interval-preserving map of Minkowski space is a Poincaré transformation.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/PoincareGroup.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-08.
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
  sorry

/-- **The translations form a normal subgroup** of the Poincaré group. -/
theorem translations_normal : (translations d).Normal := by
  sorry

/-- Conjugating the translation by `a` with `g = (b, Λ)` gives the translation by `Λ a`. -/
theorem conj_translation (g : PoincareGroup d) (a : SpaceTime d) :
    g * ⟨a, 1⟩ * g⁻¹ = ⟨g.lorentz • a, 1⟩ := by
  sorry

/-- The projection onto the Lorentz group is surjective. -/
theorem poincareToLorentz_surjective : Function.Surjective (poincareToLorentz d) := by
  sorry

/-- The kernel of the projection onto the Lorentz group is the translation subgroup. -/
theorem ker_poincareToLorentz : (poincareToLorentz d).ker = translations d := by
  sorry

/-- **The quotient by the translations is the Lorentz group**: the quotient of the Poincaré group
by the kernel of `poincareToLorentz` (which is `translations d`, `ker_poincareToLorentz`) is
isomorphic to the Lorentz group. -/
theorem quotient_translations_equiv_lorentz :
    Nonempty (PoincareGroup d ⧸ (poincareToLorentz d).ker ≃* LorentzGroup d) := by
  sorry

/-- **The Poincaré group is the semidirect product** `ℝ^{1,d} ⋊ O(1,d)` of the translations by the
Lorentz group acting on them, with product `(a₁, Λ₁)(a₂, Λ₂) = (a₁ + Λ₁ a₂, Λ₁ Λ₂)`. -/
theorem poincare_equiv_semidirectProduct :
    Nonempty (PoincareGroup d ≃*
      Multiplicative (SpaceTime d) ⋊[lorentzMulAut d] LorentzGroup d) := by
  sorry

/-- **The Poincaré action preserves the interval**: for `x ↦ Λ x + a`, the Minkowski square of the
difference of two events is unchanged, `⟪g•x − g•y, g•x − g•y⟫ₘ = ⟪x − y, x − y⟫ₘ`. -/
theorem minkowski_interval_invariant (g : PoincareGroup d) (x y : SpaceTime d) :
    ⟪g • x - g • y, g • x - g • y⟫ₘ = ⟪x - y, x - y⟫ₘ := by
  sorry

end Coelestis.SpecialRelativity
