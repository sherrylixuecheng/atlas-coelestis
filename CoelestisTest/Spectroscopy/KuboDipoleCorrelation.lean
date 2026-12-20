import Coelestis.Spectroscopy.KuboDipoleCorrelation

/-!
# SP-13 · Zero-noise phase-modulated dipole

A deterministic carrier with zero modulation satisfies the Gaussian-model
hypotheses, including quadrature on every translated observation window.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate Topology

example {Ω : Type*} (X : Ω → ℝ → ℝ) (ω₀ : ℝ) (ω : Ω) :
    kuboPhaseDipole X ω₀ ω 0 = 1 := by
  simp [kuboPhaseDipole]

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω₀ t s : ℝ) :
    (∫ ω, kuboPhaseDipole (fun _ _ => 0) ω₀ ω t *
      conj (kuboPhaseDipole (fun _ _ => 0) ω₀ ω s) ∂P) =
      Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) := by
  have hGaussian : IsGaussianProcess (fun (_ : ℝ) (_ : Ω) => (0 : ℝ)) P := by
    constructor
    intro I
    change HasGaussianLaw (fun _ : Ω => fun _ : ↥I => (0 : ℝ)) P
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    infer_instance
  have h := kubo_phase_dipole_correlation P (fun _ _ => 0) ω₀ 0
    (τ := 1) one_pos
    (fun _ a b => intervalIntegrable_const (a := a) (b := b)) hGaussian
    ?_ ?_ ?_ ?_ ?_ t s
  · simpa using h
  · intro start lag _
    refine ⟨fun _ => ∅, fun _ _ => 0, fun _ => 0, memLp_const 0, ?_, ?_⟩
    · exact Eventually.of_forall fun _ n => by simp
    · exact Eventually.of_forall fun _ => by
        simpa [kuboRandomPhase] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intros
    exact integrable_zero _ _ _
  · intros
    simp
  · simp
  · simp

end CoelestisTest.Spectroscopy
