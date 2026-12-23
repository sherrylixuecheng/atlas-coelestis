import Coelestis.SoftMatter.FrankFrameBoundary

/-! PS-74 · Zero-gradient Cartesian-box saddle-splay flux (part of PS-15). -/

set_option autoImplicit false
open Matrix MeasureTheory Set

namespace Coelestis.SoftMatter

/-- A zero gradient has zero saddle-splay bulk integral on every Cartesian box. -/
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
