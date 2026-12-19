import Coelestis.Spectroscopy.KuboGaussianPhaseLimit

/-! SP-13 · The empty observation window produces a degenerate Gaussian phase. -/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter
open scoped Topology

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ → ℝ) (hX : IsGaussianProcess (fun u ω => X ω u) P) :
    HasGaussianLaw (kuboRandomPhase X 0) P := by
  refine kubo_random_phase_gaussian_of_quadrature P X hX 0 (fun _ => ∅)
    (fun _ _ => 0) (fun _ => 0) (memLp_const 0) ?_ ?_
  · exact Eventually.of_forall (fun ω n => by simp)
  · exact Eventually.of_forall (fun ω => by
      simpa [kuboRandomPhase] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

end CoelestisTest.Spectroscopy
