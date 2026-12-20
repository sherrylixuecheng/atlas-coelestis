import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# QF-24 · Analytic strip for the uniformly accelerated two-point function

For the four-dimensional free massless scalar the usual inverse-interval
kernel restricted to the uniformly accelerated orbit has the rapidity
dependence exp(z)/(exp(z)-1)^2. Its denominator is nonzero in the open
strip between imaginary rapidities zero and minus two pi. The regularized
values near the two edges at a nonzero regulator exchange the ordering.
These identities give the proper-time inverse temperature 2π/a for this
kernel. The distributional boundary values, Wightman construction and
extension to the full wedge algebra are outside the statement.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- The dimensionless part of the accelerated scalar two-point kernel. -/
noncomputable def unruhRapidityKernel (z : ℂ) : ℂ :=
  Complex.exp z / (Complex.exp z - 1)^2

/-- The inverse-interval expression pulls back to the accelerated kernel.
The differences of the null coordinates are (1-exp(-z))/a and
(exp(z)-1)/a, where z is the complex proper-time separation times a. -/
theorem unruh_accelerated_inverse_interval (a : ℝ) (ha : a ≠ 0) (z : ℂ)
    (hz : Complex.exp z ≠ 1) :
    -1 / ((4 * (Real.pi : ℂ)^2) *
        ((1 - Complex.exp (-z)) / (a : ℂ)) * ((Complex.exp z - 1) / (a : ℂ))) =
      -((a : ℂ)^2 / (4 * (Real.pi : ℂ)^2)) * unruhRapidityKernel z := by
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hs : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have he' : 1 - (Complex.exp z)⁻¹ ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    have h'' : Complex.exp z * 1 = Complex.exp z * (Complex.exp z)⁻¹ :=
      congrArg (Complex.exp z * ·) h'
    rw [mul_one, mul_inv_cancel₀ he] at h''
    exact hz h''
  unfold unruhRapidityKernel
  rw [Complex.exp_neg]
  field_simp [haC, hpC, he, hs, he']
  <;> ring

/-- All poles are excluded from the open lower thermal strip. -/
theorem unruh_rapidity_exp_ne_one (z : ℂ) (hLower : -2 * Real.pi < z.im)
    (hUpper : z.im < 0) : Complex.exp z ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have him : z.im = (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im] using congrArg Complex.im hn
  by_cases hn0 : 0 ≤ n
  · have hnR : 0 ≤ (n : ℝ) := by exact_mod_cast hn0
    linarith [mul_nonneg hnR (show 0 ≤ 2 * Real.pi by positivity)]
  · have hn1 : n ≤ -1 := by omega
    have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
    have hb := mul_le_mul_of_nonneg_right hnR (show 0 ≤ 2 * Real.pi by positivity)
    linarith

set_option maxHeartbeats 600000 in
/-- Holomorphy on the strip corresponding to the proper-time depth 2π/a. -/
theorem unruh_accelerated_strip (a : ℝ) (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ => unruhRapidityKernel ((a : ℂ) * z))
      {z : ℂ | -(2 * Real.pi / a) < z.im ∧ z.im < 0} := by
  intro z hz
  have hLower : -2 * Real.pi < ((a : ℂ) * z).im := by
    rw [Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have h := mul_lt_mul_of_pos_left hz.1 ha
    have hScale : a * (-(2 * Real.pi / a)) = -2 * Real.pi := by
      field_simp [ha.ne']
      <;> ring
    rwa [hScale] at h
  have hUpper : ((a : ℂ) * z).im < 0 := by
    simpa [Complex.mul_im] using mul_neg_of_pos_of_neg ha hz.2
  have hExp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((a : ℂ) * w)) z := by fun_prop
  have hSub : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((a : ℂ) * w) - 1) z :=
    hExp.sub (differentiableAt_const 1)
  have hDen := hSub.pow 2
  have hn : (Complex.exp ((a : ℂ) * z) - 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (unruh_rapidity_exp_ne_one _ hLower hUpper))
  exact (hExp.div hDen hn).differentiableWithinAt

/-- The two edge regulators exchange the rapidity ordering exactly. -/
theorem unruh_rapidity_reversed_edge (z : ℂ) (hz : Complex.exp z ≠ 1) :
    unruhRapidityKernel (z - 2 * (Real.pi : ℂ) * Complex.I) =
      unruhRapidityKernel (-z) := by
  have hshift : Complex.exp (z - 2 * (Real.pi : ℂ) * Complex.I) = Complex.exp z := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
      mul_one]
  have he : Complex.exp z ≠ 0 := Complex.exp_ne_zero _
  have hs : Complex.exp z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hi : (Complex.exp z)⁻¹ - 1 ≠ 0 := by
    intro h
    have h' : (Complex.exp z)⁻¹ = 1 := sub_eq_zero.mp h
    have h'' := congrArg (Complex.exp z * ·) h'
    rw [mul_inv_cancel₀ he, mul_one] at h''
    exact hz h''.symm
  unfold unruhRapidityKernel
  rw [hshift, Complex.exp_neg]
  field_simp [he, hs, hi]
  ring

/-- At regulator depth ε, exchanging the two arguments is the same as
evaluating at strip depth 2π−ε with the unreversed real time. -/
theorem unruh_accelerated_reversed_regulator (u ε : ℝ) (hε : 0 < ε)
    (hDepth : ε < 2 * Real.pi) :
    unruhRapidityKernel ((u : ℂ) - (2 * (Real.pi : ℂ) - ε) * Complex.I) =
      unruhRapidityKernel (-(u : ℂ) - (ε : ℂ) * Complex.I) := by
  let z : ℂ := -(u : ℂ) - (ε : ℂ) * Complex.I
  have him : z.im = -ε := by simp [z, Complex.mul_im, Complex.sub_im]
  have hPole := unruh_rapidity_exp_ne_one z (by rw [him]; linarith) (by rw [him]; linarith)
  have hUpper : -z - 2 * (Real.pi : ℂ) * Complex.I =
      (u : ℂ) - (2 * (Real.pi : ℂ) - ε) * Complex.I := by dsimp [z]; ring
  have hNeg : Complex.exp (-z) ≠ 1 := by
    rw [Complex.exp_neg]
    intro h
    exact hPole (by simpa using congrArg Inv.inv h)
  simpa only [hUpper, neg_neg] using unruh_rapidity_reversed_edge (-z) hNeg

end Coelestis.QuantumFieldTheory
