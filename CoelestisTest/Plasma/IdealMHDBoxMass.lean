import Coelestis.Plasma.IdealMHDBoxMass

/-! Uniform density at rest has zero box mass rate. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Set

example (a b : Fin 3 → ℝ) (ρ₀ : ℝ) :
    mhdBoxFlux a b (fun _ j => ρ₀ * (0 : Fin 3 → ℝ) j) = 0 := by
  simp [mhdBoxFlux]

example (a b : Fin 3 → ℝ) (hab : a ≤ b) (t : ℝ) (ρ₀ : ℝ) :
    HasDerivAt (fun _ : ℝ => ∫ _ in Icc a b, ρ₀) 0 t := by
  have h := ideal_mhd_mass_box_balance a b hab t (fun _ _ => ρ₀) (fun _ _ => 0)
    contDiff_const contDiff_const (by intro x hx; simp)
  simpa [mhdBoxFlux] using h

end CoelestisTest.Plasma
