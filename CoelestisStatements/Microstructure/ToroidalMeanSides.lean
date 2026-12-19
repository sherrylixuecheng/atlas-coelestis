import Mathlib.Tactic

/-!
# MK-21 · Six sides on average in a trivalent toroidal map

Take a finite cellular map with real-valued counts obtained from its integer
incidence multiplicities. Use Euler characteristic zero for the torus and count
edge ends at vertices and edge sides at faces. Loops and an edge bordering the
same face twice contribute with multiplicity. The statement isolates the counting
consequence from the topological Euler formula and does not assume all faces
have six sides. It also records the exact correction for arbitrary characteristic.
-/

open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Euler and incidence counting imply a correction of `-6 χ / F` to the mean. -/
theorem trivalent_mean_sides {F : Type*} [Fintype F] [Nonempty F]
    (sides : F → ℕ) (V E : ℕ) (χ : ℝ)
    (hEuler : (V : ℝ) - E + Fintype.card F = χ)
    (hvertices : 3 * V = 2 * E)
    (hfaces : ∑ f, sides f = 2 * E) :
    (∑ f, (sides f : ℝ)) / Fintype.card F = 6 - 6 * χ / Fintype.card F := by
  sorry

/-- For a torus the incidence mean is exactly six. -/
theorem toroidal_mean_sides {F : Type*} [Fintype F] [Nonempty F]
    (sides : F → ℕ) (V E : ℕ)
    (hEuler : (V : ℝ) - E + Fintype.card F = 0)
    (hvertices : 3 * V = 2 * E) (hfaces : ∑ f, sides f = 2 * E) :
    (∑ f, (sides f : ℝ)) / Fintype.card F = 6 := by
  sorry

end Coelestis.Microstructure
