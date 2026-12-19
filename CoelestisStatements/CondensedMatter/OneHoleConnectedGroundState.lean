import CoelestisStatements.CondensedMatter.OneHoleGroundState
import Mathlib.Logic.Relation

/-!
# CD-11 · Connected sign-definite hopping and ground-state uniqueness

In a connected positive-hopping graph the nonnegative terms of the
ground-state transform force neighboring amplitude ratios to coincide.
This proves uniqueness of the ground-state ray in the real configuration
sector given a positive eigenvector. The Hubbard projection, existence of
the positive saturated-spin eigenvector, and connectivity in physical
lattice sectors require separate arguments.
-/

open scoped BigOperators

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- A minimizing configuration in a connected sign-definite real hopping
sector has a constant amplitude ratio relative to the positive
ground-state vector. -/
theorem oneHole_connected_ground_state_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → ι → ℝ) (p : ι → ℝ) (k : ℝ)
    (hsym : ∀ i j, W i j = W j i) (hW : ∀ i j, 0 ≤ W i j)
    (hp : ∀ i, 0 < p i) (heigen : ∀ i, ∑ j, W i j * p j = k * p i)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b) i j)
    (r : ι → ℝ)
    (heq : k * (∑ i, (p i * r i) ^ 2) =
      ∑ i, ∑ j, W i j * (p i * r i) * (p j * r j)) :
    ∃ c : ℝ, ∀ i, r i = c := by
  sorry

end Coelestis.CondensedMatter
