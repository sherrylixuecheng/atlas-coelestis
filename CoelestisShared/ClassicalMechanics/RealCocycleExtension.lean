import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# A group extension defined by a normalized real cocycle

A normalized cocycle for the trivial action on the additive reals twists
multiplication on a group times the real line. Its cocycle law gives associativity.
The resulting short exact sequence uses Mathlib's `GroupExtension`.
These definitions take the cocycle and its laws as data, so proofs in the two
Atlas trees use the same group operations and the same extension.

Catalogue id: CM-21. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- A normalized real two-cocycle for the trivial action on ℝ. -/
@[ext]
structure RealCentralCocycle (G : Type*) [Group G] where
  value : G → G → ℝ
  one_left : ∀ g, value 1 g = 0
  one_right : ∀ g, value g 1 = 0
  cocycle : ∀ g h k, value g h + value (g * h) k = value h k + value g (h * k)

/-- The carrier of a group twisted by a real two-cocycle. -/
@[ext]
structure RealCocycleExtensionElement {G : Type*} [Group G] (c : RealCentralCocycle G) where
  base : G
  central : ℝ

namespace RealCocycleExtensionElement

variable {G : Type*} [Group G] (c : RealCentralCocycle G)

noncomputable instance realCocycleExtensionGroup : Group (RealCocycleExtensionElement c) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.base * y.base, x.central + y.central + c.value x.base y.base⟩
  inv x := ⟨x.base⁻¹, -x.central - c.value x.base⁻¹ x.base⟩
  mul_assoc x y z := by
    apply RealCocycleExtensionElement.ext
    · exact mul_assoc x.base y.base z.base
    · change (x.central + y.central + c.value x.base y.base) + z.central +
          c.value (x.base * y.base) z.base =
        x.central + (y.central + z.central + c.value y.base z.base) +
          c.value x.base (y.base * z.base)
      linear_combination c.cocycle x.base y.base z.base
  one_mul x := by
    apply RealCocycleExtensionElement.ext
    · exact one_mul x.base
    · change 0 + x.central + c.value 1 x.base = x.central
      rw [c.one_left, zero_add, add_zero]
  mul_one x := by
    apply RealCocycleExtensionElement.ext
    · exact mul_one x.base
    · change x.central + 0 + c.value x.base 1 = x.central
      rw [c.one_right, add_zero, add_zero]
  inv_mul_cancel x := by
    apply RealCocycleExtensionElement.ext
    · exact inv_mul_cancel x.base
    · change (-x.central - c.value x.base⁻¹ x.base) + x.central +
        c.value x.base⁻¹ x.base = 0
      abel

variable {c}

@[simp] theorem one_base : (1 : RealCocycleExtensionElement c).base = 1 := rfl

@[simp] theorem one_central : (1 : RealCocycleExtensionElement c).central = 0 := rfl

@[simp] theorem mul_base (x y : RealCocycleExtensionElement c) :
    (x * y).base = x.base * y.base := rfl

@[simp] theorem mul_central (x y : RealCocycleExtensionElement c) :
    (x * y).central = x.central + y.central + c.value x.base y.base := rfl

end RealCocycleExtensionElement

/-- The exact sequence from the additive real coordinate to the twisted group
and its original base group. -/
noncomputable def realCocycleGroupExtension {G : Type*} [Group G] (c : RealCentralCocycle G) :
    GroupExtension (Multiplicative ℝ) (RealCocycleExtensionElement c) G where
  inl :=
    { toFun := fun z => ⟨1, Multiplicative.toAdd z⟩
      map_one' := rfl
      map_mul' := fun x y => by
        apply RealCocycleExtensionElement.ext
        · change (1 : G) = 1 * 1
          rw [mul_one]
        · change Multiplicative.toAdd (x * y) =
            Multiplicative.toAdd x + Multiplicative.toAdd y + c.value 1 1
          rw [c.one_left, add_zero, toAdd_mul] }
  rightHom :=
    { toFun := RealCocycleExtensionElement.base
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  inl_injective := fun x y h => by
    exact congrArg (fun u : RealCocycleExtensionElement c => Multiplicative.ofAdd u.central) h
  range_inl_eq_ker_rightHom := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      rfl
    · intro hx
      change x.base = 1 at hx
      refine ⟨Multiplicative.ofAdd x.central, ?_⟩
      exact RealCocycleExtensionElement.ext hx.symm rfl
  rightHom_surjective := fun g => ⟨⟨g, 0⟩, rfl⟩

end Coelestis.ClassicalMechanics
