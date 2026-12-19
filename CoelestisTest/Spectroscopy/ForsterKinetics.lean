import Coelestis.Spectroscopy.ForsterKinetics

/-! # Nonzero forward transfer at a collinear geometry
At zero polar angles the orientation amplitude is −2, giving finite transfer
and an integrated transfer probability of four fifths at unit distance. -/
namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory

example : forsterDipoleCoupling 1 0 0 0 1 = -2 := by
  norm_num [forsterDipoleCoupling, Real.sin_zero, Real.cos_zero]

example : (∫ t : ℝ in Set.Ioi 0, 4 * Real.exp (-5 * t)) = 4 / 5 := by
  have h := forster_efficiency_from_flux (kD := 1) (S := 1) (R := 1)
    (by norm_num) (by norm_num) (by norm_num) 1 0 0 0
  norm_num [forsterDipoleCoupling, PhotoLean.Forster.kappaSq, PhotoLean.Forster.fretEff6,
    Real.sin_zero, Real.cos_zero] at h ⊢
  exact h

end CoelestisTest.Spectroscopy
