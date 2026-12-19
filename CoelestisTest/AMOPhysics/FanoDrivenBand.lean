import Coelestis.AMOPhysics.FanoDrivenBand

open Coelestis.AMOPhysics Complex

example : ∃ (A : ℂ) (ψ : ℝ → ℂ), Continuous ψ ∧
    I * A - (∫ u in (-1 : ℝ)..1, ψ u) = 1 ∧
    ∀ u : ℝ, (I - (u : ℂ)) * ψ u = A + 1 := by
  simpa using fano_driven_band_exists (-1) 1 0 1 1 (fun _ => 1)
    (by norm_num) continuous_const I (by simp)

example : fanoBandShift (-1) 1 0 (fun _ => 1) = 0 := by
  simp [fanoBandShift, fanoFlatShift]
