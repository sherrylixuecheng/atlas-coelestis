import Coelestis.QuantumFieldTheory.GoldstoneSpectralProbeCompactness

set_option autoImplicit false

open Filter MeasureTheory
open scoped NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A single unit-weight level at energy one has first probe integral one
and second probe integral zero in the subsequential measure. -/
example : ∃ μ : FiniteMeasure ℝ≥0,
    (∫ x, goldstoneSoftCutoff 0 x ∂(μ : Measure ℝ≥0)) = 1 ∧
    (∫ x, goldstoneSoftCutoff 1 x ∂(μ : Measure ℝ≥0)) = 0 := by
  obtain ⟨_, μ, _, h⟩ := goldstone_spectral_probe_subsequence
    (ι := fun _ => Unit) (fun _ _ => 1) (fun _ _ => 1) (M := 1)
    (Eventually.of_forall fun _ => by simp)
  simp only [Fintype.sum_unique, norm_one, one_pow, mul_one] at h
  have hProbeZero := tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds (h 0)
  have hProbeOne := tendsto_nhds_unique (l := (atTop : Filter ℕ)) tendsto_const_nhds (h 1)
  have hCutoffZero : goldstoneSoftCutoff 0 (1 : ℝ≥0) = 1 := by norm_num [goldstoneSoftCutoff]
  have hCutoffOne : goldstoneSoftCutoff 1 (1 : ℝ≥0) = 0 := by norm_num [goldstoneSoftCutoff]
  rw [hCutoffZero] at hProbeZero
  rw [hCutoffOne] at hProbeOne
  exact ⟨μ, hProbeZero.symm, hProbeOne.symm⟩

end Coelestis.QuantumFieldTheory
