import CoelestisStatements.AdvancedQuantum.MagneticFluxResolvent
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# QA-11 · Angular differential Hamiltonian and its Fourier symbol

Identify the periodic position-space Fourier coefficient with Mathlib's
AddCircle coefficient. Integration by parts gives the derivative symbol
on the smooth periodic domain, hence the squared magnetic momentum has
the same energy multiplier as the existing square-summable resolvent.
This identifies the differential operator on its smooth core.
The self-adjoint closure and planar scattering remain separate.
-/

set_option autoImplicit false

open MeasureTheory Complex

namespace Coelestis.AdvancedQuantum

/-- Fourier coefficient of a lifted position-space wave on the angular circle. -/
noncomputable def abAngularCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), abRingMode (-n) x * f x

/-- This is the genuine Haar-normalized Mathlib circle Fourier coefficient. -/
theorem ab_angular_coeff_eq_circle (f : ℝ → ℂ) (n : ℤ) :
    abAngularCoeff f n =
      AddCircle.fourierCoeffOn (a := 0) (b := 2 * Real.pi) (by positivity) f n := by
  rw [abAngularCoeff, AddCircle.fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul]
  have hInt : (∫ x in (0 : ℝ)..(2 * Real.pi), abRingMode (-n) x * f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), AddCircle.fourier (-n) (x : AddCircle (2 * Real.pi)) • f x := by
    apply intervalIntegral.integral_congr
    intro x _
    change abRingMode (-n) x * f x = AddCircle.fourier (-n) (x : AddCircle (2 * Real.pi)) * f x
    rw [AddCircle.fourier_coe_apply, abRingMode]
    apply congrArg (fun y : ℂ => Complex.exp y * f x)
    push_cast
    field_simp [Real.pi_ne_zero] <;> ring
  rw [← hInt]
  push_cast <;> rfl

/-- Smooth periodic differentiation has the Fourier multiplier i n. -/
theorem ab_angular_coeff_derivative (f df : ℝ → ℂ) (n : ℤ)
    (hf : Continuous f) (hdf : Continuous df)
    (hDeriv : ∀ x, HasDerivAt f (df x) x) (hPer : f (2 * Real.pi) = f 0) :
    abAngularCoeff df n = ((n : ℂ) * I) * abAngularCoeff f n := by
  let K := abRingMode (-n)
  let c : ℂ := -(n : ℂ) * I
  have hK : Continuous K := by unfold K abRingMode; fun_prop
  have hK' (x : ℝ) : HasDerivAt K (c * K x) x := by
    have hx := ((hasDerivAt_id x).ofReal_comp.const_mul ((-n : ℤ) : ℂ)).mul_const I
    convert hx.cexp using 1
    · rfl
    · simp only [id, K, abRingMode, c, Int.cast_neg, Complex.ofReal_one, mul_one]
      ring
  have hEnd : K (2 * Real.pi) = K 0 := by
    simpa [K] using abRingMode_periodic (-n) 0
  have hIP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2 * Real.pi) hK.continuousOn hf.continuousOn
    (fun x _ => hK' x) (fun x _ => hDeriv x)
    ((hK.const_mul c).intervalIntegrable _ _) (hdf.intervalIntegrable _ _)
  simp only [hEnd, hPer, sub_self, zero_sub, mul_assoc, intervalIntegral.integral_const_mul] at hIP
  change (1 / (2 * Real.pi) : ℂ) * (∫ x in (0 : ℝ)..(2 * Real.pi), K x * df x) =
    (n : ℂ) * I * ((1 / (2 * Real.pi) : ℂ) * (∫ x in (0 : ℝ)..(2 * Real.pi), K x * f x))
  rw [hIP]
  dsimp [c]
  ring

/-- The kinetic momentum has the shifted multiplier n−flux. -/
theorem ab_angular_coeff_momentum (flux : ℝ) (f df : ℝ → ℂ) (n : ℤ)
    (hf : Continuous f) (hdf : Continuous df)
    (hDeriv : ∀ x, HasDerivAt f (df x) x) (hPer : f (2 * Real.pi) = f 0) :
    abAngularCoeff (abRingMomentum flux f) n = ((n : ℂ) - flux) * abAngularCoeff f n := by
  let K := abRingMode (-n)
  have hK : Continuous K := by unfold K abRingMode; fun_prop
  have hPoint (x : ℝ) :
      K x * abRingMomentum flux f x =
        (-I) * (K x * df x) - (flux : ℂ) * (K x * f x) := by
    rw [abRingMomentum, (hDeriv x).deriv]
    ring
  have hLinear : abAngularCoeff (abRingMomentum flux f) n =
      (-I) * abAngularCoeff df n - (flux : ℂ) * abAngularCoeff f n := by
    change (1 / (2 * Real.pi) : ℂ) * (∫ x in (0 : ℝ)..(2 * Real.pi),
      K x * abRingMomentum flux f x) = _
    simp_rw [hPoint]
    rw [intervalIntegral.integral_sub (f := fun x => -I * (K x * df x))
      (g := fun x => (flux : ℂ) * (K x * f x))
      (((hK.mul hdf).const_mul (-I)).intervalIntegrable _ _)
      (((hK.mul hf).const_mul (flux : ℂ)).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const_mul, abAngularCoeff, K]
    ring
  rw [hLinear, ab_angular_coeff_derivative f df n hf hdf hDeriv hPer]
  linear_combination -(n : ℂ) * abAngularCoeff f n * Complex.I_sq

/-- On the twice differentiable periodic core, the Hamiltonian formula is
the same multiplier as that of the Fourier resolvent. -/
theorem ab_angular_coeff_hamiltonian (flux : ℝ) (f df ddf : ℝ → ℂ) (n : ℤ)
    (hf : Continuous f) (hdf : Continuous df) (hddf : Continuous ddf)
    (hDeriv : ∀ x, HasDerivAt f (df x) x) (hDeriv2 : ∀ x, HasDerivAt df (ddf x) x)
    (hPer : f (2 * Real.pi) = f 0) (hPerD : df (2 * Real.pi) = df 0) :
    abAngularCoeff (abRingMomentum flux (abRingMomentum flux f)) n =
      abRingEnergy flux n * abAngularCoeff f n := by
  have hEq : abRingMomentum flux f = fun x => -I * df x - (flux : ℂ) * f x := by
    funext x
    rw [abRingMomentum, (hDeriv x).deriv]
  have hCont : Continuous (abRingMomentum flux f) := by
    rw [hEq]
    exact (hdf.const_mul (-I)).sub (hf.const_mul (flux : ℂ))
  have hPer' : abRingMomentum flux f (2 * Real.pi) = abRingMomentum flux f 0 := by
    simp only [hEq, hPer, hPerD]
  have hCont' : Continuous (fun x => -I * ddf x - (flux : ℂ) * df x) :=
    (hddf.const_mul (-I)).sub (hdf.const_mul (flux : ℂ))
  have hDeriv' (x : ℝ) : HasDerivAt (abRingMomentum flux f) (-I * ddf x - (flux : ℂ) * df x) x := by
    rw [hEq]
    exact ((hDeriv2 x).const_mul (-I)).sub ((hDeriv x).const_mul (flux : ℂ))
  rw [ab_angular_coeff_momentum flux _ _ n hCont hCont' hDeriv' hPer',
    ab_angular_coeff_momentum flux f df n hf hdf hDeriv hPer, abRingEnergy]
  push_cast
  ring

end Coelestis.AdvancedQuantum
