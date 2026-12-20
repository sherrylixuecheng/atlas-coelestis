import Coelestis.Elasticity.BurgersLiftedFrank
set_option autoImplicit false
open Set Filter Topology
namespace Coelestis.Elasticity
/-- Human reference: Burgers, Proc. Phys. Soc. A 52 (1940), 508,
https://doi.org/10.1088/0959-5309/52/2/311, and Frank's circuit formulation
of dislocations.  This assembly is the sampled, lattice-valued face-charge
version under the explicit separation bound. -/
theorem burgers_parent_frank_assembly {E V : Type*} [NormedAddCommGroup E]
    (L : AddSubgroup E) (r : ℝ)
    (hsep : ∀ a : E, a ∈ L → a ≠ 0 → 2 * r ≤ ‖a‖)
    (q : V → E ⧸ L) (e : V → V → E)
    (hs : ∀ i j, ‖e i j‖ < r)
    (hq : ∀ i j, QuotientAddGroup.mk' L (e i j) = q j - q i) :
    (∀ a b c, burgersTriangle e a b c ∈ L) ∧
    (∀ a b c d, burgersTriangle e b c d + burgersTriangle e a d c +
      burgersTriangle e a b d + burgersTriangle e a c b = 0) ∧
    (∀ a b c d, burgersTriangle e a b d = 0 → burgersTriangle e a c b = 0 →
      burgersTriangle e b c d = burgersTriangle e a c d) :=
  burgers_frank_from_samples L r hsep q e hs hq
end Coelestis.Elasticity
