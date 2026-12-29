import Coelestis.Spectroscopy.KuboSpectrumParentAssembly

/-!
# SP-13 · Finite-window and modulation checks

The unmodulated dipole with a nonzero carrier meets the hypotheses of the
finite-window formula. The fast-modulation covariance at zero lag is one.
-/

set_option autoImplicit false

open Coelestis.Spectroscopy MeasureTheory ProbabilityTheory

private theorem zero_isGaussianProcess :
    IsGaussianProcess (fun (_ : ℝ) (_ : Unit) => (0 : ℝ)) (Measure.dirac ()) := by
  constructor
  intro I
  change HasGaussianLaw (fun _ : Unit => fun _ : ↥I => (0 : ℝ)) (Measure.dirac ())
  refine ⟨aemeasurable_const, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul]
  infer_instance

example (n : ℕ) :=
  kubo_finite_window_spectrum_of_continuous_paths (Measure.dirac ()) (fun _ _ => 0)
    2 3 0 (τ := 1) one_pos zero_isGaussianProcess (fun _ => continuous_const)
    (fun _ => measurable_const) (fun _ => by simp) (fun _ _ => by simp) n

example : kuboCovarianceKernel 0 (1 / Real.sqrt 2) 2 0 = 1 := by
  rw [kubo_covariance_fast_modulation (by norm_num) le_rfl]
  simp [kuboFastPhase]
