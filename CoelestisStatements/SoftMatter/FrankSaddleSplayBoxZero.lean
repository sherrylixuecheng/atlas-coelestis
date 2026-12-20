import CoelestisStatements.SoftMatter.FrankFrameBoundary

/-!
# PS-15 · Zero-gradient Cartesian-box saddle-splay flux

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
  have h := frank_saddleSplay_box_flux
    a b hab (fun _ => n₀) (fun _ => 0)
    (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ => hasFDerivAt_const _ _)
    (fun _ _ _ => hasFDerivAt_const _ _)
    (by simp) (by simp)
    (by simp [frankSaddleDensity])
  simpa [frankSaddleSplayCurrent, frankSaddleDensity] using h

end Coelestis.SoftMatter
