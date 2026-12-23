import CoelestisStatements.SoftMatter.FrankFrameBoundary

/-!
# PS-74 · Zero-gradient Cartesian-box saddle-splay flux (part of PS-15)

For a constant director with vanishing gradient on a Cartesian box, the
saddle-splay bulk integral and every oriented face flux vanish. This is a
finite-dimensional consistency corollary of the box boundary formula.
-/

set_option autoImplicit false
open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- A constant director and zero gradient have zero saddle-splay box flux. -/
theorem frank_saddleSplay_box_flux_zero
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (n₀ : Fin 3 → ℝ) :
    (∫ x in Icc a b, frankSaddleDensity ((fun _ => 0) x)) =
      ∑ j : Fin 3,
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent n₀ 0 j) -
        (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
          frankSaddleSplayCurrent n₀ 0 j)) := by
  sorry

end Coelestis.SoftMatter
