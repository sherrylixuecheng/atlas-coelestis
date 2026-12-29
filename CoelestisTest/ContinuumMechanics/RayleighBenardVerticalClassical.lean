import Coelestis.ContinuumMechanics.RayleighBenardVerticalClassical

/-! Nonzero fundamental sine temperature data attain their initial interval profile. -/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped NNReal

namespace Coelestis.ContinuumMechanics

example :
    ∃ (w θ : ℝ → ℝ → ℝ), ∀ t > 0,
      w t 0 = 0 ∧ θ t 1 = 0 ∧
      ∀ z, HasDerivAt (fun s => θ s z) (rayleighBenardVertical 1 (θ t) z + w t z) t := by
  let g := fun z => Real.sin (Real.pi * z)
  have hg : MemLp g 2 (volume.restrict (Ioc 0 1)) :=
    memLp_interval_of_continuousOn (by dsimp [g]; fun_prop) 2
  obtain ⟨w, θ, _, _, _, _, _, _, _, h⟩ :=
    rayleigh_benard_vertical_classical_ivp 1 1 1 one_pos 0 g MemLp.zero hg
  refine ⟨w, θ, ?_⟩
  intro t ht
  obtain ⟨hw₀, _, _, hθ₁, _, _, hEq⟩ := h t ht
  exact ⟨hw₀, hθ₁, fun z => (hEq z).2.2.2.2.2.2.2⟩

end Coelestis.ContinuumMechanics
