import Coelestis.Electromagnetism.KirchhoffClassicalCauchy

/-! Tests for the classical three-dimensional Kirchhoff evolution with constant nonzero data. -/

set_option autoImplicit false

open MeasureTheory Sphere3 WaveEquation.Kirchhoff

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

-- Both data obey the differentiability hypotheses and give the prescribed initial velocity.
example (x : Space 3) :
    HasDerivAt (fun t => waveEvolution 2 (fun _ => (2 : ℂ)) (fun _ => (3 : ℂ)) t x) 3 0 :=
  (kirchhoff_classical_cauchy_problem (by norm_num) contDiff_const contDiff_const).2.2.1 x

-- A spatially constant field with velocity three grows linearly from displacement two.
example (x : Space 3) :
    waveEvolution 2 (fun _ => (2 : ℂ)) (fun _ => (3 : ℂ)) 1 x = 5 := by
  have hS (k : ℂ) (t : ℝ) : wavePropagator 2 t (fun _ => k) x = (t : ℂ) * k := by
    unfold wavePropagator sphericalIntegral
    rw [integral_const, Measure.real, sphereMeasure_univ, ENNReal.toReal_ofReal (by positivity)]
    rw [Complex.real_smul]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hfun : (fun s => wavePropagator 2 s (fun _ => (2 : ℂ)) x) =
      fun s : ℝ => (s : ℂ) * 2 := funext (hS 2)
  have hd : HasDerivAt (fun s : ℝ => (s : ℂ) * 2) 2 1 := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const (2 : ℂ)
  rw [waveEvolution, hfun, hd.deriv, hS]
  norm_num

end CoelestisTest.Electromagnetism
