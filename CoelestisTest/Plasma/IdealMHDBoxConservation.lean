import Coelestis.Plasma.IdealMHDBoxConservation

/-! Stationary uniform pressure has diagonal stress and zero net box flux. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Set

example (p : ℝ) (i : Fin 3) : idealMHDMomentumFlux 1 p 0 0 i i = p := by
  simp [idealMHDMomentumFlux]

example (a b : Fin 3 → ℝ) (p : ℝ) (i : Fin 3) :
    mhdBoxFlux a b (fun _ j => idealMHDMomentumFlux 1 p 0 0 i j) = 0 := by
  simp [mhdBoxFlux]

example (a b : Fin 3 → ℝ) (hab : a ≤ b) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => ∫ _ in Icc a b, (1 : ℝ)) 0 t := by
  have h := mhd_box_balance a b hab t (fun _ _ => 1) (fun _ _ => 0)
    contDiff_const (differentiable_const _) (by intro x hx; simp)
  simpa [mhdBoxFlux] using h

end CoelestisTest.Plasma
