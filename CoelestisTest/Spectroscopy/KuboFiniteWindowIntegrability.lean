import Coelestis.Spectroscopy.KuboFiniteWindowIntegrability

/-! Contract check for the finite-window Kubo kernel integrability theorem. -/

set_option autoImplicit false
open MeasureTheory
open Complex
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy

#check demodulated_dipole_kernel_integrable_of_bound

example {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Ω × (ℝ × ℝ))) [IsFiniteMeasure μ]
    (D : Ω → ℝ → ℂ) (ν B : ℝ)
    (hMeas : AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) μ)
    (hBound : ∀ᵐ p ∂μ, ‖demodulatedDipole D ν p.1 p.2.1 *
      conj (demodulatedDipole D ν p.1 p.2.2)‖ ≤ B) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) μ := by
  exact demodulated_dipole_kernel_integrable_of_bound μ D ν B hMeas hBound

/-- Concrete instance: a single-frequency dipole `D(t) = exp(2 i t)` demodulated at the detuned
frequency `ν = 3`, sampled on the window `[0, 5]²` with a point-mass ensemble. Every kernel
value has modulus one, so the bound `B = 1` holds and the theorem gives integrability. -/
example : Integrable (fun p : Unit × (ℝ × ℝ) =>
      demodulatedDipole (fun (_ : Unit) (t : ℝ) => Complex.exp (I * ((2 * t : ℝ) : ℂ))) 3
          p.1 p.2.1 *
        conj (demodulatedDipole (fun (_ : Unit) (t : ℝ) => Complex.exp (I * ((2 * t : ℝ) : ℂ)))
          3 p.1 p.2.2))
      ((Measure.dirac ()).prod
        ((volume.restrict (Set.Icc (0 : ℝ) 5)).prod (volume.restrict (Set.Icc (0 : ℝ) 5)))) := by
  have hc : Continuous (fun q : ℝ × ℝ =>
      demodulatedDipole (fun (_ : Unit) (t : ℝ) => Complex.exp (I * ((2 * t : ℝ) : ℂ))) 3 ()
          q.1 *
        conj (demodulatedDipole (fun (_ : Unit) (t : ℝ) => Complex.exp (I * ((2 * t : ℝ) : ℂ)))
          3 () q.2)) := by
    simp only [demodulatedDipole, dipolePeriodogramPhase]
    refine Continuous.mul ?_ (Complex.continuous_conj.comp ?_) <;> fun_prop
  refine demodulated_dipole_kernel_integrable_of_bound _ _ 3 1
    ((hc.stronglyMeasurable.comp_measurable measurable_snd).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun p => le_of_eq ?_
  simp only [demodulatedDipole, dipolePeriodogramPhase, norm_mul, Complex.norm_conj,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_I_mul_ofReal, mul_one]

end Coelestis.Spectroscopy
