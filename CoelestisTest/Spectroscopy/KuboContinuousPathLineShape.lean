import Coelestis.Spectroscopy.KuboContinuousPathLineShape

/-!
# SP-13 · Tests for the continuous-path Kubo line shape

The zero process is a centered Gaussian process with continuous, measurable paths and
covariance `0 = 0² e^{-|v-u|/τ}`. It satisfies every hypothesis of the dephasing,
correlation and kernel theorems together, and the known answers are an undamped phase
factor and a pure carrier correlation. The `Δ ≠ 0` theorems need a nondegenerate
continuous Gaussian process (e.g. an Ornstein–Uhlenbeck modification), which is not
constructed here.
-/

set_option autoImplicit false

namespace CoelestisTest.Spectroscopy

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate Topology

private lemma zero_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsGaussianProcess (fun (_ : ℝ) (_ : Ω) => (0 : ℝ)) P := by
  constructor
  intro I
  change HasGaussianLaw (fun _ : Ω => fun _ : ↥I => (0 : ℝ)) P
  refine ⟨aemeasurable_const, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  infer_instance

/-- Witness: the zero process meets all hypotheses of the dephasing theorem at once. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {s t : ℝ} (hst : s ≤ t) :
    (∫ ω, Complex.exp (Complex.I * ((∫ u in s..t, (fun (_ : Ω) (_ : ℝ) => (0 : ℝ)) ω u : ℝ)
      : ℂ)) ∂P) =
      (Real.exp (-((0 : ℝ) ^ 2 * 1 ^ 2 * (Real.exp (-(t - s) / 1) + (t - s) / 1 - 1))) : ℂ) :=
  kubo_continuous_increment_dephasing P (fun _ _ => 0) (zero_isGaussianProcess P)
    (fun _ => continuous_const) 0 one_pos (fun _ => by simp) (fun _ _ => by simp) hst

/-- Known answer: with zero modulation the dipole correlation is the bare carrier. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω₀ t s : ℝ) :
    (∫ ω, kuboPhaseDipole (fun _ _ => 0) ω₀ ω t *
      conj (kuboPhaseDipole (fun _ _ => 0) ω₀ ω s) ∂P) =
      Complex.exp (Complex.I * (↑(ω₀ * (t - s)) : ℂ)) := by
  have h := kubo_phase_dipole_correlation_of_continuous P (fun _ _ => 0) ω₀ 0 (τ := 1) one_pos
    (zero_isGaussianProcess P) (fun _ => continuous_const) (fun _ => by simp)
    (fun _ _ => by simp) t s
  rw [h]
  simp [kuboCovarianceKernel, kuboRelaxationEnvelope]

/-- Witness for the kernel theorem: the zero process has continuous measurable paths. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω₀ ν : ℝ) (n : ℕ) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole (fun _ _ => 0) ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole (fun _ _ => 0) ω₀) ν p.1 p.2.2))
      (P.prod ((volume.restrict (Icc 0 ((n : ℝ) + 1))).prod
        (volume.restrict (Icc 0 ((n : ℝ) + 1))))) :=
  kubo_phase_dipole_kernel_integrable_of_continuous P (fun _ _ => 0) ω₀ ν
    (fun _ => continuous_const) (fun _ => measurable_const) n

/-- Known answer: at unit lag with `Δ = τ = 1` the Kubo envelope is `exp(-e^{-1})`. -/
example : kuboRelaxationEnvelope 1 1 1 = (Real.exp (-(Real.exp (-1))) : ℂ) := by
  unfold kuboRelaxationEnvelope
  norm_num

end CoelestisTest.Spectroscopy
