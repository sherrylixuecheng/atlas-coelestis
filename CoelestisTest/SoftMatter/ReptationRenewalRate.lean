import Coelestis.SoftMatter.ReptationRenewalRate

/-! PS-11 · Constant cycle lengths bracket each nonnegative real time. -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.SoftMatter

example : ∀ᶠ t : ℝ in atTop,
    (∑ _i ∈ Finset.range ⌊t⌋₊, (1 : ℝ)) ≤ t ∧
      t < ∑ _i ∈ Finset.range (⌊t⌋₊ + 1), (1 : ℝ) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa using And.intro (Nat.floor_le ht) (Nat.lt_floor_add_one t)

end Coelestis.SoftMatter
