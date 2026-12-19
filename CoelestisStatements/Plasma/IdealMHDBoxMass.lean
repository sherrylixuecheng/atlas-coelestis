import CoelestisStatements.Plasma.IdealMHDBoxConservation

/-!
# PL-06 · Mass balance on a fixed Cartesian box

For C¹ density and velocity satisfying the advective continuity equation,
the derivative of the mass in a fixed box is minus the outward transport
of density by the fluid. The product rule gives the conservative flux
and the fixed-box divergence identity yields the integral balance.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Matrix Set
open scoped BigOperators

local notation "R3" => (Fin 3 → ℝ)

/-- Fixed-volume mass balance from the material continuity equation. -/
theorem ideal_mhd_mass_box_balance
    (a b : R3) (hab : a ≤ b) (t : ℝ) (ρ : ℝ → R3 → ℝ) (u : ℝ → R3 → R3)
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hMass : ∀ x ∈ Icc a b, fderiv ℝ (fun s => ρ s x) t 1 +
      fderiv ℝ (ρ t) x (u t x) +
      ρ t x * (∑ j, fderiv ℝ (u t) x (Pi.single j 1) j) = 0) :
    HasDerivAt (fun s => ∫ x in Icc a b, ρ s x)
      (-mhdBoxFlux a b (fun x j => ρ t x * u t x j)) t := by
  sorry

end Coelestis.Plasma
