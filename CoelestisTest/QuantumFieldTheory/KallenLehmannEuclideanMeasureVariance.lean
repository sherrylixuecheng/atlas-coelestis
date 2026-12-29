import Coelestis.QuantumFieldTheory.KallenLehmannEuclideanMeasureVariance
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Two equally weighted levels at zero and two give unit variance at
time zero. Lebesgue measure on the energy interval [0,2] gives a genuine
continuous spectrum with strict decrease between times zero and one. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory Filter MeasureTheory ProbabilityTheory Set

private noncomputable def twoLevel : Measure ℝ :=
  Measure.dirac 0 + Measure.dirac 2

private theorem twoLevel_nonzero : twoLevel ≠ 0 := by
  intro h
  have hMass := congrArg (fun ν : Measure ℝ => ν univ) h
  simp [twoLevel] at hMass

private theorem twoLevel_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂twoLevel) = f 0 + f 2 := by
  rw [twoLevel, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [integral_dirac]

private theorem twoLevel_time (t : ℝ) : t ∈ euclideanSpectralTimeDomain twoLevel := by
  have hDomain : integrableExpSet id twoLevel = univ := by
    apply eq_univ_of_forall
    intro s
    change Integrable (fun x : ℝ => Real.exp (s * x)) (Measure.dirac 0 + Measure.dirac 2)
    exact integrable_add_measure.mpr ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
  simp [euclideanSpectralTimeDomain, hDomain]

example : deriv (euclideanSpectralEffectiveEnergy twoLevel) 0 = -1 := by
  have hMass : twoLevel.real univ = 2 := by
    norm_num [measureReal_def, twoLevel, Measure.add_apply]
  rw [(euclidean_spectral_effective_energy_hasDerivAt _ twoLevel_nonzero (twoLevel_time 0)).deriv]
  norm_num [euclideanSpectralVariance, euclideanSpectralEffectiveEnergy,
    euclideanSpectralMoment, twoLevel_integral, hMass]

private noncomputable def intervalSpectrum : Measure ℝ := volume.restrict (Icc 0 2)

private theorem intervalSpectrum_nonzero : intervalSpectrum ≠ 0 := by
  intro h
  have hMass := congrArg (fun ν : Measure ℝ => ν univ) h
  norm_num [intervalSpectrum, Measure.restrict_apply, Real.volume_Icc] at hMass

private theorem intervalSpectrum_time (t : ℝ) :
    t ∈ euclideanSpectralTimeDomain intervalSpectrum := by
  have hDomain : integrableExpSet id intervalSpectrum = univ := by
    apply eq_univ_of_forall
    intro s
    change IntegrableOn (fun x : ℝ => Real.exp (s * x)) (Icc 0 2) volume
    have hCont : Continuous (fun x : ℝ => Real.exp (s * x)) := by fun_prop
    exact hCont.continuousOn.integrableOn_compact isCompact_Icc
  simp [euclideanSpectralTimeDomain, hDomain]

private theorem intervalSpectrum_spread : ¬ ∃ c : ℝ, ∀ᵐ x ∂intervalSpectrum, x = c := by
  rintro ⟨c, hc⟩
  have hSingle : intervalSpectrum {c} = 0 := by
    unfold intervalSpectrum
    exact measure_singleton c
  have hNot : ∀ᵐ x ∂intervalSpectrum, x ≠ c := by
    rw [ae_iff]
    simpa using hSingle
  have hFalse : ∀ᵐ x ∂intervalSpectrum, False := by
    filter_upwards [hc, hNot] with x hx hnx using hnx hx
  have hZero : intervalSpectrum univ = 0 := by simpa [ae_iff] using hFalse
  exact intervalSpectrum_nonzero (Measure.measure_univ_eq_zero.mp hZero)

example : euclideanSpectralEffectiveEnergy intervalSpectrum 1 <
    euclideanSpectralEffectiveEnergy intervalSpectrum 0 :=
  euclidean_spectral_effective_energy_strictAntiOn _ intervalSpectrum_nonzero intervalSpectrum_spread
    (intervalSpectrum_time 0) (intervalSpectrum_time 1) (by norm_num)

end CoelestisTest.QuantumFieldTheory
