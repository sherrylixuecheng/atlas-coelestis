import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Fourier harmonics of the Lorentzian Peierls core (EA-10 supplement)

The continuum arctangent core has a Lorentzian slope. Its Fourier transform
is an exponential in the absolute spatial frequency. We prove the transform
by evaluating the positive and negative half-line integrals of the exponential
profile and applying Fourier inversion. Thus at reciprocal lattice frequencies
the coefficients have ratio `exp(-2πw/b)`, with no phenomenological
exponential-decay assumption. Applying Poisson summation to the actual
periodized core and identifying its energy density are separate steps.
-/

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace

namespace Coelestis.Elasticity

set_option autoImplicit false


/-- The normalized continuum core slope for width `w`. -/
noncomputable def pnLorentzianSlope (w x : ℝ) : ℂ :=
  (w / (Real.pi * (w ^ 2 + x ^ 2)) : ℝ)

/-- The Fourier transform of the exponential profile is its normalized
Lorentzian inverse. -/
theorem pn_exponential_fourier (w : ℝ) (hw : 0 < w) :
    Integrable (fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ)) ∧
    𝓕 (fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ)) = pnLorentzianSlope w := by
  let f := fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ)
  have ha : 0 < 2 * Real.pi * w := by positivity
  have hPosHalf (ξ : ℝ) (x : ℝ) (hx : 0 ≤ x) :
      Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I) * f x =
      Complex.exp ((-(2 * Real.pi * w : ℝ) - (2 * Real.pi * ξ : ℝ) * Complex.I) * x) := by
    simp only [f, abs_of_nonneg hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [show ⟪x, ξ⟫_ℝ = ξ * x by simp [RCLike.inner_apply]]
    push_cast
    ring
  have hNegHalf (ξ : ℝ) (x : ℝ) (hx : x ≤ 0) :
      Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I) * f x =
      Complex.exp (((2 * Real.pi * w : ℝ) - (2 * Real.pi * ξ : ℝ) * Complex.I) * x) := by
    simp only [f, abs_of_nonpos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [show ⟪x, ξ⟫_ℝ = ξ * x by simp [RCLike.inner_apply]]
    push_cast
    ring
  have hPos (ξ : ℝ) :
      IntegrableOn (fun x : ℝ =>
        Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I) * f x) (Ioi 0) := by
    apply (integrableOn_exp_mul_complex_Ioi (a := -(2 * Real.pi * w : ℝ) -
      (2 * Real.pi * ξ : ℝ) * Complex.I) _ 0).congr_fun _ measurableSet_Ioi
    · simp [Complex.mul_re, ha]
    · exact fun x hx => (hPosHalf ξ x hx.le).symm
  have hNeg (ξ : ℝ) :
      IntegrableOn (fun x : ℝ =>
        Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I) * f x) (Iic 0) := by
    apply (integrableOn_exp_mul_complex_Iic (a := (2 * Real.pi * w : ℝ) -
      (2 * Real.pi * ξ : ℝ) * Complex.I) _ 0).congr_fun _ measurableSet_Iic
    · simp [Complex.mul_re, ha]
    · exact fun x hx => (hNegHalf ξ x hx).symm
  have hInt (ξ : ℝ) : Integrable (fun x : ℝ =>
      Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) : ℂ) * Complex.I) * f x) := by
    have h := (hPos ξ).union (hNeg ξ)
    simpa only [← Set.compl_Ioi, Set.union_compl_self, integrableOn_univ] using h
  refine ⟨?_, ?_⟩
  · change Integrable f
    simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul] using hInt 0
  funext ξ
  rw [Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [← integral_add_compl measurableSet_Ioi (hInt ξ), compl_Ioi]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hPosHalf ξ x hx.le),
    setIntegral_congr_fun measurableSet_Iic (hNegHalf ξ)]
  let A : ℂ := (2 * Real.pi * w : ℝ)
  let B : ℂ := (2 * Real.pi * ξ : ℝ) * Complex.I
  have hA : 0 < A.re := by simpa [A] using ha
  have hB : B.re = 0 := by simp [B, Complex.mul_re]
  have hR : (-A - B).re < 0 := by simp [hB, hA]
  have hL : 0 < (A - B).re := by simp [hB, hA]
  change (∫ x : ℝ in Ioi 0, Complex.exp ((-A - B) * x)) +
    (∫ x : ℝ in Iic 0, Complex.exp ((A - B) * x)) = _
  rw [integral_exp_mul_complex_Ioi hR, integral_exp_mul_complex_Iic hL]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hR' : -A - B ≠ 0 := fun h => hR.ne (by simp [h])
  have hL' : A - B ≠ 0 := fun h => hL.ne' (by simp [h])
  have hSq : (Real.pi : ℂ) * ((w : ℂ) ^ 2 + (ξ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show Real.pi * (w ^ 2 + ξ ^ 2) ≠ 0 by positivity)
  have hDen : (w : ℂ) ^ 2 + (ξ : ℂ) ^ 2 ≠ 0 := right_ne_zero_of_mul hSq
  unfold pnLorentzianSlope
  push_cast
  field_simp [hR', hL', hSq]
  dsimp [A, B]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  field_simp [hDen] <;> ring

/-- The normalized Lorentzian has the exponential Peierls harmonics. -/
theorem pn_lorentzian_fourier (w : ℝ) (hw : 0 < w) :
    𝓕 (pnLorentzianSlope w) = fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ) := by
  let f := fun t : ℝ => (Real.exp (-(2 * Real.pi * w) * |t|) : ℂ)
  obtain ⟨hInt, hEq⟩ := pn_exponential_fourier w hw
  have hLor : Integrable (pnLorentzianSlope w) := by
    have h := (integrable_inv_one_add_mul_sq (b := w⁻¹) (inv_ne_zero hw.ne')).const_mul
      ((Real.pi * w)⁻¹)
    have hOfReal := h.ofReal (𝕜 := ℂ)
    apply hOfReal.congr
    filter_upwards with t
    unfold pnLorentzianSlope
    congr 1
    have hDen : Real.pi * (w ^ 2 + t ^ 2) ≠ 0 := by positivity
    apply (eq_div_iff hDen).2
    field_simp [hw.ne', Real.pi_ne_zero] <;> ring
  have hCont : Continuous f := by dsimp [f]; fun_prop
  have hFInt : Integrable (𝓕 f) := by rw [hEq]; exact hLor
  have hInv := hCont.fourierInv_fourier_eq hInt hFInt
  have hFinal : 𝓕⁻ (pnLorentzianSlope w) = f := by rwa [hEq] at hInv
  funext t
  have hNeg := congrFun hFinal (-t)
  simpa [Real.fourierInv_eq_fourier_neg, f] using hNeg
/-- At nonnegative reciprocal-lattice frequencies, the continuum core has
exactly the geometric harmonic ratio of the Peierls sampling profile. -/
theorem pn_lorentzian_reciprocal_harmonic (w b : ℝ) (hw : 0 < w) (hb : 0 < b)
    (n : ℕ) :
    𝓕 (pnLorentzianSlope w) ((n : ℝ) / b) =
      ((Real.exp (-(2 * Real.pi * w / b)) ^ n : ℝ) : ℂ) := by
  rw [pn_lorentzian_fourier w hw]
  change (↑(Real.exp (-(2 * Real.pi * w) * |(n : ℝ) / b|)) : ℂ) = _
  rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / b), ← Real.exp_natCast_mul]
  congr 2
  ring

end Coelestis.Elasticity
