import Coelestis.ContinuumMechanics.RayleighBenardVerticalReconstruction

/-! Reconstruction with zero velocity and a nonzero sine temperature profile (FL-20). -/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped NNReal

namespace Coelestis.ContinuumMechanics

example :
    ∃ (W T : ℕ → ℝ → ℝ) (w θ : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))),
      (∀ n, W n 0 = 0 ∧ T n 0 = intervalCoefficient (fun z => Real.sin (Real.pi * z)) n) ∧
      Continuous w ∧ Continuous θ ∧
      ∀ t : ℝ≥0,
        HasSum (fun n => (W n t : ℂ) • sineL2Mode n) (w t) ∧
        HasSum (fun n => (T n t : ℂ) • sineL2Mode n) (θ t) := by
  let g := fun z => Real.sin (Real.pi * z)
  have hg : MemLp g 2 (volume.restrict (Ioc 0 1)) :=
    memLp_interval_of_continuousOn (by dsimp [g]; fun_prop) 2
  obtain ⟨W, T, w, θ, h₀, _, hw, hθ, _, _, hS⟩ :=
    rayleigh_benard_vertical_l2_reconstruction 1 1 1 one_pos 0 g MemLp.zero hg
  exact ⟨W, T, w, θ, fun n => ⟨by simpa [intervalCoefficient] using (h₀ n).1, (h₀ n).2⟩,
    hw, hθ, hS⟩

end Coelestis.ContinuumMechanics
