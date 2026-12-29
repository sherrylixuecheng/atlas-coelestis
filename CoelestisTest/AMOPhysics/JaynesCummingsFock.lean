import Coelestis.AMOPhysics.JaynesCummingsFock

/-!
# Tests for the Jaynes–Cummings block decomposition (AM-11)

* Known answers: the vacuum Rabi coupling `⟨e, 0|H|g, 1⟩ = g`; the diagonal energy
  `⟨g, 2|H|g, 2⟩ = 2ω_c − ω_a/2`; `|e, 0⟩` and `|g, 1⟩` have excitation number `1`.
* Non-vacuity: states `|e, 0⟩` and `|e, 1⟩` have different excitation numbers, so the
  conservation theorem applies and gives `⟨e, 0|H|e, 1⟩ = 0`.
-/

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics

/-- Known answer: the vacuum Rabi coupling. -/
example (ωc ωa g : ℝ) : jcEntry ωc ωa g (true, 0) (false, 1) = g := by
  simp [jcEntry]

/-- Known answer: a diagonal energy in the ground manifold. -/
example (ωc ωa g : ℝ) : jcEntry ωc ωa g (false, 2) (false, 2) = 2 * ωc - ωa / 2 := by
  simp [jcEntry]

/-- Known answer: excitation numbers of the first block. -/
example : jcExcitation (true, 0) = 1 ∧ jcExcitation (false, 1) = 1 := ⟨rfl, rfl⟩

/-- Non-vacuity witness: different excitation numbers, so the matrix element vanishes. -/
example (ωc ωa g : ℝ) : jcEntry ωc ωa g (true, 0) (true, 1) = 0 :=
  jcEntry_eq_zero_of_excitation_ne ωc ωa g (true, 0) (true, 1) (by decide)

end Coelestis.AMOPhysics.Test
