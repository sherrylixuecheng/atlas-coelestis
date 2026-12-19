import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# EA-08 · Burgers closure and discrete Frank balance

Choose a lattice as an additive subgroup of the ambient displacement group and
assign a lattice translation to each oriented reference edge. The Burgers
closure is the integer linear combination of these translations along a
circuit. Adding the oriented boundaries of defect-free faces leaves the
closure unchanged, which is the discrete deformation rule for comparing
circuits along the same line. At a tetrahedral link of a node the four outward
oriented triangle closures sum to zero, since each oriented edge is counted
once in each sense. This is a discrete circuit formulation. Construction of
circuits from an atomistic displacement field and continuum limits are separate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Elasticity

/-- Lattice-valued signed closure for a finitely supported integer edge chain. -/
noncomputable def burgersClosure {E V : Type*} [AddCommGroup E] (L : AddSubgroup E)
    (step : V → L) : (V →₀ ℤ) →ₗ[ℤ] L :=
  Finsupp.linearCombination ℤ step

/-- Adding the sum of defect-free face boundaries preserves the Burgers closure. -/
theorem burgersClosure_face_deformation {E V F : Type*} [AddCommGroup E]
    (L : AddSubgroup E) (step : V → L) (c d : V →₀ ℤ)
    (faces : Finset F) (boundary : F → (V →₀ ℤ))
    (hmove : d = c + ∑ f ∈ faces, boundary f)
    (hclean : ∀ f ∈ faces, burgersClosure L step (boundary f) = 0) :
    burgersClosure L step d = burgersClosure L step c := by
  rw [hmove, map_add, map_sum, Finset.sum_eq_zero hclean, add_zero]

/-- Closure of a triangle traversed in the stated order. -/
def burgersTriangle {E A : Type*} [AddCommGroup E] (step : A → A → E)
    (a b c : A) : E :=
  step a b + step b c + step c a

/-- Frank balance on a tetrahedral link, with all four faces outward-oriented. -/
theorem burgersTriangle_frank_balance {E A : Type*} [AddCommGroup E]
    (step : A → A → E) (hreverse : ∀ a b, step a b = -step b a)
    (a b c d : A) :
    burgersTriangle step b c d + burgersTriangle step a d c +
      burgersTriangle step a b d + burgersTriangle step a c b = 0 := by
  unfold burgersTriangle
  rw [hreverse c b, hreverse d c, hreverse b d, hreverse d a, hreverse a c, hreverse b a]
  abel

end Coelestis.Elasticity
