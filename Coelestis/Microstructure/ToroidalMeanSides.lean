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
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hv : (3 : ℝ) * V = 2 * E := by exact_mod_cast hvertices
  have hf : (∑ f, (sides f : ℝ)) = 2 * E := by exact_mod_cast hfaces
  rw [hf]
  field_simp
  linarith

/-- For a torus the incidence mean is exactly six. -/
theorem toroidal_mean_sides {F : Type*} [Fintype F] [Nonempty F]
    (sides : F → ℕ) (V E : ℕ)
    (hEuler : (V : ℝ) - E + Fintype.card F = 0)
    (hvertices : 3 * V = 2 * E) (hfaces : ∑ f, sides f = 2 * E) :
    (∑ f, (sides f : ℝ)) / Fintype.card F = 6 := by
  simpa using trivalent_mean_sides sides V E 0 hEuler hvertices hfaces

end Coelestis.Microstructure
