import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# First-zero size broadening of a finite stack (SS-26)

A stack of N ≥ 2 identical planes scatters coherently with a common unit amplitude and
spacing d > 0. The finite geometric sum gives the normalized kinematic intensity.
At reciprocal Bragg centers the phase increment is an integer multiple of 2π. About
such a center the first zeros have offsets ±2π/(N d), and the intervening intensity
is positive. The derivative of q = 4π sin(α/2)/λ at α = 2θ gives the linearized
first-zero separation 2λ/(N d cos θ) in the angle α, measured in radians.

The proof uses chord lengths on the unit circle and the sign of sine between
successive zeros. The model uses a first-zero width with the size convention N d.
It omits FWHM calibration, strain and instrument broadening.
-/

set_option autoImplicit false

noncomputable section

namespace Coelestis.SolidState

open scoped BigOperators

/-- Equal unit-amplitude contributions from the planes at positions j d. -/
def scherrerAmplitude (N : ℕ) (d q : ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) ^ j

/-- Squared amplitude in units of the coherent peak intensity N². -/
def scherrerIntensity (N : ℕ) (d q : ℝ) : ℝ :=
  ‖scherrerAmplitude N d q‖ ^ 2 / (N : ℝ) ^ 2

/-- The geometric phase sum away from a coherent peak. -/
theorem scherrer_amplitude_eq (N : ℕ) (d q : ℝ)
    (hPhase : Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) ≠ 1) :
    scherrerAmplitude N d q =
      (Complex.exp (Complex.I * (((N : ℝ) * (q * d) : ℝ) : ℂ)) - 1) /
      (Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) - 1) := by
  rw [scherrerAmplitude, geom_sum_eq hPhase, ← Complex.exp_natCast_mul]
  have hArg : (N : ℂ) * (Complex.I * ((q * d : ℝ) : ℂ)) =
      Complex.I * (((N : ℝ) * (q * d) : ℝ) : ℂ) := by
    push_cast <;> ring
  rw [hArg]

/-- The normalized intensity in terms of the sine ratio wherever the denominator is nonzero. -/
theorem scherrer_intensity_eq (N : ℕ) (d q : ℝ) (hSin : Real.sin (q * d / 2) ≠ 0) :
    scherrerIntensity N d q =
      (Real.sin ((N : ℝ) * (q * d / 2)) ^ 2 / Real.sin (q * d / 2) ^ 2) /
        (N : ℝ) ^ 2 := by
  have hPhase : Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) ≠ 1 := by
    intro h
    have hNorm := Complex.norm_exp_I_mul_ofReal_sub_one (q * d)
    rw [h, sub_self, norm_zero] at hNorm
    exact hSin ((mul_eq_zero.mp (norm_eq_zero.mp hNorm.symm)).resolve_left (by norm_num))
  rw [scherrerIntensity, scherrer_amplitude_eq N d q hPhase, norm_div,
    Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (N : ℝ) * (q * d) / 2 = (N : ℝ) * (q * d / 2) by ring]
  simp only [div_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  field_simp [hSin] <;> ring

/-- An integer multiple of 2π in the phase increment leaves the phase sum unchanged. -/
theorem scherrer_amplitude_add_bragg (N : ℕ) (d q₀ δ : ℝ) (m : ℤ)
    (hBragg : q₀ * d = 2 * Real.pi * (m : ℝ)) :
    scherrerAmplitude N d (q₀ + δ) = scherrerAmplitude N d δ := by
  have hArg : Complex.I * (((q₀ + δ) * d : ℝ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
        Complex.I * ((δ * d : ℝ) : ℂ) := by
    rw [add_mul, hBragg]
    push_cast <;> ring
  simp only [scherrerAmplitude, hArg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- At a Bragg center the normalized intensity is one and bounds the intensity everywhere. -/
theorem scherrer_peak (N : ℕ) (d q₀ : ℝ) (m : ℤ) (hN : 0 < N)
    (hBragg : q₀ * d = 2 * Real.pi * (m : ℝ)) :
    scherrerIntensity N d q₀ = 1 ∧ ∀ q : ℝ, scherrerIntensity N d q ≤ 1 := by
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hAmp : scherrerAmplitude N d q₀ = (N : ℂ) := by
    rw [← add_zero q₀, scherrer_amplitude_add_bragg N d q₀ 0 m hBragg]
    simp [scherrerAmplitude]
  constructor
  · rw [scherrerIntensity, hAmp, Complex.norm_natCast]
    exact div_self (pow_ne_zero 2 hNreal.ne')
  · intro q
    have hNorm : ‖scherrerAmplitude N d q‖ ≤ (N : ℝ) := by
      calc
        ‖scherrerAmplitude N d q‖ ≤
            ∑ j ∈ Finset.range N, ‖Complex.exp (Complex.I * ((q * d : ℝ) : ℂ)) ^ j‖ :=
          norm_sum_le _ _
        _ = (N : ℝ) := by
          simp only [norm_pow, Complex.norm_exp_I_mul_ofReal (q * d), one_pow]
          simp
    rw [scherrerIntensity, div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2

/-- The nearest reciprocal zeros about a Bragg center bound an interval of positive intensity. -/
theorem scherrer_first_zeros (N : ℕ) (d q₀ : ℝ) (m : ℤ) (hN : 2 ≤ N) (hd : 0 < d)
    (hBragg : q₀ * d = 2 * Real.pi * (m : ℝ)) :
    let z := 2 * Real.pi / ((N : ℝ) * d)
    scherrerIntensity N d (q₀ + z) = 0 ∧ scherrerIntensity N d (q₀ - z) = 0 ∧
      ∀ δ : ℝ, |δ| < z → 0 < scherrerIntensity N d (q₀ + δ) := by
  let z := 2 * Real.pi / ((N : ℝ) * d)
  change scherrerIntensity N d (q₀ + z) = 0 ∧ scherrerIntensity N d (q₀ - z) = 0 ∧
    ∀ δ : ℝ, |δ| < z → 0 < scherrerIntensity N d (q₀ + δ)
  have hNtwo : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : 0 < (N : ℝ) := by linarith
  have hNd := mul_pos hNr hd
  have hzArg : z * d / 2 = Real.pi / (N : ℝ) := by
    unfold z
    field_simp [hNr.ne', hd.ne'] <;> ring
  have hzSin : Real.sin (z * d / 2) ≠ 0 := by
    rw [hzArg]
    apply (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hNr) _).ne'
    apply (div_lt_iff₀ hNr).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (N : ℝ) - 2 by linarith), Real.pi_pos]
  have hzNum : (N : ℝ) * (z * d / 2) = Real.pi := by
    rw [hzArg]
    field_simp [hNr.ne'] <;> ring
  have hNegArg : -z * d / 2 = -(z * d / 2) := by ring
  have hNegNum : (N : ℝ) * (-z * d / 2) = -Real.pi := by
    rw [hNegArg, mul_neg, hzNum]
  have hNegSin : Real.sin (-z * d / 2) ≠ 0 := by
    rw [hNegArg, Real.sin_neg]
    exact neg_ne_zero.mpr hzSin
  have hShift (δ : ℝ) : scherrerIntensity N d (q₀ + δ) = scherrerIntensity N d δ := by
    unfold scherrerIntensity
    rw [scherrer_amplitude_add_bragg N d q₀ δ m hBragg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hShift, scherrer_intensity_eq N d z hzSin, hzNum]
    simp
  · rw [sub_eq_add_neg, hShift, scherrer_intensity_eq N d (-z) hNegSin, hNegNum]
    simp [Real.sin_neg]
  · intro δ hδ
    by_cases hZero : δ = 0
    · rw [hZero, add_zero, (scherrer_peak N d q₀ m (by omega) hBragg).1]
      exact zero_lt_one
    have hδd := (lt_div_iff₀ hNd).mp (show |δ| < 2 * Real.pi / ((N : ℝ) * d) from hδ)
    have hScaled : |(N : ℝ) * (δ * d / 2)| < Real.pi := by
      rw [abs_mul, abs_of_pos hNr, abs_div, abs_mul, abs_of_pos hd,
        abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      calc
        _ = |δ| * ((N : ℝ) * d) / 2 := by ring
        _ < Real.pi := (div_lt_iff₀ (by norm_num)).mpr (by linarith)
    have hArg : |δ * d / 2| < Real.pi := by
      have hLe : |δ * d / 2| ≤ (N : ℝ) * |δ * d / 2| := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N : ℝ) by linarith)
            (abs_nonneg (δ * d / 2)))
      rw [abs_mul, abs_of_pos hNr] at hScaled
      exact hLe.trans_lt hScaled
    have hSin (x : ℝ) (hx : x ≠ 0) (hBound : |x| < Real.pi) : Real.sin x ≠ 0 := by
      rcases lt_or_gt_of_ne hx with hNeg | hPos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hNeg (abs_lt.mp hBound).1).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hPos (abs_lt.mp hBound).2).ne'
    have hArgNe : δ * d / 2 ≠ 0 := div_ne_zero (mul_ne_zero hZero hd.ne') (by norm_num)
    have hDen := hSin (δ * d / 2) hArgNe hArg
    have hNum := hSin ((N : ℝ) * (δ * d / 2)) (mul_ne_zero hNr.ne' hArgNe) hScaled
    rw [hShift, scherrer_intensity_eq N d δ hDen]
    exact div_pos (div_pos (sq_pos_of_ne_zero hNum) (sq_pos_of_ne_zero hDen)) (pow_pos hNr 2)

/-- Scalar reciprocal transfer as a function of the scattering angle α = 2θ. -/
def scherrerTransfer (lam α : ℝ) : ℝ :=
  4 * Real.pi * Real.sin (α / 2) / lam

/-- Derivative in the scattering angle, evaluated at the Bragg angle θ. -/
theorem scherrer_hasDerivAt_transfer (lam θ : ℝ) :
    HasDerivAt (scherrerTransfer lam) (2 * Real.pi * Real.cos θ / lam) (2 * θ) := by
  have h := (((hasDerivAt_id' (2 * θ)).div_const (2 : ℝ)).sin.const_mul
    (4 * Real.pi)).div_const lam
  change HasDerivAt (fun α : ℝ => 4 * Real.pi * Real.sin (α / 2) / lam) _ _
  apply h.congr_deriv
  change 4 * Real.pi * (Real.cos (2 * θ / 2) * (1 / 2)) / lam =
    2 * Real.pi * Real.cos θ / lam
  rw [show 2 * θ / 2 = θ by ring]
  ring

/-- Intensity using the first-order transfer at α = 2θ and angular displacement δα. -/
def scherrerLinearizedIntensity (N : ℕ) (d lam θ δα : ℝ) : ℝ :=
  scherrerIntensity N d
    (scherrerTransfer lam (2 * θ) + deriv (scherrerTransfer lam) (2 * θ) * δα)

/-- The first zeros of the linearized profile and their separation in the angle 2θ. -/
theorem scherrer_linearized_width (N : ℕ) (d lam θ : ℝ) (m : ℤ)
    (hN : 2 ≤ N) (hd : 0 < d) (hlam : 0 < lam) (hcos : 0 < Real.cos θ)
    (hBragg : scherrerTransfer lam (2 * θ) * d = 2 * Real.pi * (m : ℝ)) :
    let a := lam / ((N : ℝ) * d * Real.cos θ)
    scherrerLinearizedIntensity N d lam θ a = 0 ∧
      scherrerLinearizedIntensity N d lam θ (-a) = 0 ∧
      (∀ δα : ℝ, |δα| < a → 0 < scherrerLinearizedIntensity N d lam θ δα) ∧
      a - (-a) = 2 * lam / ((N : ℝ) * d * Real.cos θ) := by
  let a := lam / ((N : ℝ) * d * Real.cos θ)
  let s := 2 * Real.pi * Real.cos θ / lam
  let z := 2 * Real.pi / ((N : ℝ) * d)
  change scherrerLinearizedIntensity N d lam θ a = 0 ∧
    scherrerLinearizedIntensity N d lam θ (-a) = 0 ∧
    (∀ δα : ℝ, |δα| < a → 0 < scherrerLinearizedIntensity N d lam θ δα) ∧
    a - (-a) = 2 * lam / ((N : ℝ) * d * Real.cos θ)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < s := by
    unfold s
    positivity
  have hsa : s * a = z := by
    unfold s a z
    field_simp [hNr.ne', hd.ne', hlam.ne', hcos.ne'] <;> ring
  have hFirst : scherrerIntensity N d (scherrerTransfer lam (2 * θ) + z) = 0 ∧
      scherrerIntensity N d (scherrerTransfer lam (2 * θ) - z) = 0 ∧
      ∀ δ : ℝ, |δ| < z → 0 < scherrerIntensity N d (scherrerTransfer lam (2 * θ) + δ) :=
    scherrer_first_zeros N d (scherrerTransfer lam (2 * θ)) m hN hd hBragg
  have hProfile (δα : ℝ) : scherrerLinearizedIntensity N d lam θ δα =
      scherrerIntensity N d (scherrerTransfer lam (2 * θ) + s * δα) := by
    rw [scherrerLinearizedIntensity, (scherrer_hasDerivAt_transfer lam θ).deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hProfile, hsa]
    exact hFirst.1
  · rw [hProfile, mul_neg, hsa, ← sub_eq_add_neg]
    exact hFirst.2.1
  · intro δα hδα
    rw [hProfile]
    apply hFirst.2.2
    rw [abs_mul, abs_of_pos hs, ← hsa]
    exact mul_lt_mul_of_pos_left hδα hs
  · unfold a
    rw [sub_neg_eq_add, ← add_div]
    ring

end Coelestis.SolidState
