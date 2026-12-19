import BosonicLean.Fock.Ladder
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# AM-26 · Principal quadratures of a single-mode squeezed vacuum

Use the Schrödinger representation in the principal quadrature frame, with
(X=x) and (P=-i\,d/dx\,/2), so that the vacuum variance is (1/4).
The real Gaussian wavefunction has inverse squared width (b=2e^{2r}).
Normalization and the second moment follow from the Gaussian integral and
the Gamma recurrence. Differentiation gives the conjugate quadrature's
second moment. The product saturates the canonical Robertson bound.

This is the centered, pure squeezed-vacuum case. It uses explicit wavefunctions
and does not construct the exponential squeeze operator on its Hilbert-space domain.
Separately, in the formal Fock model the Bogoliubov vacuum equation forces every
odd photon-number coefficient to vanish. The two representations are not
identified in this file.
-/

namespace Coelestis.AMOPhysics

open MeasureTheory Real Set

/-- Normalized real Gaussian envelope whose squared modulus is proportional to
`exp (-b * x²)` when `b > 0`. -/
noncomputable def squeezeGaussian (b x : ℝ) : ℝ :=
  √(1 / √(π / b)) * exp (-(b / 2) * x ^ 2)

/-- The two second moments, in the principal frame, of a centered real wavefunction.
The factor `1/4` in the derivative norm comes from `P = -i/2 · d/dx`. -/
noncomputable def squeezeXSecond (ψ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (x * ψ x) ^ 2

noncomputable def squeezePSecond (ψ : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, (deriv ψ x) ^ 2) / 4

private theorem squeezeGaussian_sq (b x : ℝ) (hb : 0 < b) :
    squeezeGaussian b x ^ 2 = (1 / √(π / b)) * exp (-b * x ^ 2) := by
  rw [squeezeGaussian, mul_pow, Real.sq_sqrt (by positivity), pow_two, ← Real.exp_add]
  congr 2
  ring

/-- The Gaussian packet has unit norm for positive inverse squared width. -/
theorem squeezeGaussian_normalized (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, squeezeGaussian b x ^ 2) = 1 := by
  simp_rw [squeezeGaussian_sq b _ hb]
  rw [integral_const_mul, integral_gaussian, one_div_mul_cancel]
  positivity

/-- The position mean vanishes. The momentum mean is also zero: its real
expectation integrand for a real envelope is identically zero. -/
theorem squeezeGaussian_xMean (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x * squeezeGaussian b x ^ 2) = 0 := by
  let f : ℝ → ℝ := fun x => x * squeezeGaussian b x ^ 2
  change (∫ x, f x) = 0
  have h := (Homeomorph.neg ℝ).measurableEmbedding.integral_map
    (μ := (volume : Measure ℝ)) f
  change (∫ x, f x ∂Measure.map Neg.neg volume) = ∫ x, f (-x) at h
  rw [Measure.map_neg_eq_self] at h
  have hodd (x : ℝ) : f (-x) = -f x := by
    dsimp [f]
    rw [squeezeGaussian_sq b _ hb, squeezeGaussian_sq b _ hb, neg_sq, neg_mul]
  simp_rw [hodd, integral_neg] at h
  linarith

private lemma squeezeGaussian_momentIntegral (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2)) = √(π / b) / (2 * b) := by
  have heven : (fun x : ℝ => x ^ 2 * exp (-b * x ^ 2)) =
      fun x : ℝ => |x| ^ 2 * exp (-b * |x| ^ 2) := by
    funext x
    rw [sq_abs]
  conv_lhs => rw [heven, integral_comp_abs (f := fun x : ℝ => x ^ 2 * exp (-b * x ^ 2))]
  simp_rw [← Real.rpow_two]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hb]
  have hGamma : Gamma (3 / 2) = (1 / 2) * √π := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
  norm_num at *
  rw [hGamma, Real.sqrt_div Real.pi_nonneg, show (-(3 / 2) : ℝ) = -(1 / 2 + 1) by ring,
    Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : √b ≠ 0 := by positivity
  field_simp

private theorem deriv_squeezeGaussian (b x : ℝ) :
    deriv (squeezeGaussian b) x = -b * x * squeezeGaussian b x := by
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(b / 2))).exp.const_mul
    (√(1 / √(π / b)))
  change HasDerivAt (squeezeGaussian b) _ x at h
  rw [h.deriv]
  dsimp [squeezeGaussian]
  ring

/-- The Gaussian with `b = 2 exp(2r)` is annihilated by the principal-frame
Bogoliubov annihilator `exp(r) X + i exp(-r) P`, using `P = -i/2 · d/dx`. -/
theorem squeezedVacuum_annihilation (r x : ℝ) :
    exp r * x * squeezeGaussian (2 * exp (2 * r)) x +
      (exp (-r) / 2) * deriv (squeezeGaussian (2 * exp (2 * r))) x = 0 := by
  rw [deriv_squeezeGaussian]
  have he : exp (-r) * exp (2 * r) = exp r := by
    rw [← Real.exp_add, show -r + 2 * r = r by ring]
  calc
    _ = (exp r - exp (-r) * exp (2 * r)) * x *
        squeezeGaussian (2 * exp (2 * r)) x := by ring
    _ = 0 := by rw [he, sub_self, zero_mul, zero_mul]

/-- Variances of the centered Gaussian quadratures. -/
theorem squeezeGaussian_variances (b : ℝ) (hb : 0 < b) :
    squeezeXSecond (squeezeGaussian b) = 1 / (2 * b) ∧
      squeezePSecond (squeezeGaussian b) = b / 8 := by
  have hx : squeezeXSecond (squeezeGaussian b) = 1 / (2 * b) := by
    unfold squeezeXSecond
    simp_rw [mul_pow, squeezeGaussian_sq b _ hb]
    have heq (x : ℝ) :
        x ^ 2 * (1 / √(π / b) * exp (-b * x ^ 2)) =
          (1 / √(π / b)) * (x ^ 2 * exp (-b * x ^ 2)) := by ring
    simp_rw [heq, integral_const_mul, squeezeGaussian_momentIntegral b hb]
    have hs : √(π / b) ≠ 0 := by positivity
    field_simp
  refine ⟨hx, ?_⟩
  have heq (x : ℝ) :
      deriv (squeezeGaussian b) x ^ 2 = b ^ 2 * (x * squeezeGaussian b x) ^ 2 := by
    rw [deriv_squeezeGaussian]
    ring
  simp_rw [squeezePSecond, heq, integral_const_mul]
  change b ^ 2 * squeezeXSecond (squeezeGaussian b) / 4 = b / 8
  rw [hx]
  field_simp
  ring

/-- In the principal frame the squeezed-vacuum quadrature variances are
`exp (-2r)/4` and `exp (2r)/4`. -/
theorem squeezedVacuum_variances (r : ℝ) :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * r))) = exp (-(2 * r)) / 4 ∧
      squeezePSecond (squeezeGaussian (2 * exp (2 * r))) = exp (2 * r) / 4 := by
  obtain ⟨hx, hp⟩ := squeezeGaussian_variances (2 * exp (2 * r)) (by positivity)
  rw [hx, hp, Real.exp_neg]
  constructor <;> ring

/-- The variance product saturates the squared canonical Robertson bound. -/
theorem squeezedVacuum_minimumUncertainty (r : ℝ) :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * r))) *
      squeezePSecond (squeezeGaussian (2 * exp (2 * r))) = 1 / 16 := by
  obtain ⟨hx, hp⟩ := squeezedVacuum_variances r
  rw [hx, hp]
  calc
    exp (-(2 * r)) / 4 * (exp (2 * r) / 4) =
        (exp (-(2 * r)) * exp (2 * r)) / 16 := by ring
    _ = 1 / 16 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Positive squeeze parameter lowers the first variance below the vacuum level
and increases the conjugate variance. -/
theorem squeezedVacuum_belowVacuum (r : ℝ) (hr : 0 < r) :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * r))) < 1 / 4 ∧
      1 / 4 < squeezePSecond (squeezeGaussian (2 * exp (2 * r))) := by
  obtain ⟨hx, hp⟩ := squeezedVacuum_variances r
  rw [hx, hp]
  constructor
  · exact div_lt_div_of_pos_right (Real.exp_lt_one_iff.mpr (by linarith)) (by norm_num)
  · exact div_lt_div_of_pos_right (Real.one_lt_exp_iff.mpr (by positivity)) (by norm_num)

open BosonicLean.Fock BosonicLean.Fock.FormalFock

/-- For the one-mode Bogoliubov vacuum equation `(a + q a†) ψ = 0`
(`q = exp(i φ) tanh r` physically), every odd number-basis coefficient vanishes.
The assertion is about formal coefficients, so square-summability is not needed. -/
theorem bogoliubovVacuum_oddCoefficients (q : ℂ) (ψ : FormalFock Unit ℂ)
    (hψ : annihilate () ψ + q • create () ψ = 0) (k : ℕ) :
    ψ.coeff (Finsupp.single () (2 * k + 1)) = 0 := by
  have hcoeff (n : ℕ) := congrArg (fun f : FormalFock Unit ℂ =>
    f.coeff (Finsupp.single () n)) hψ
  induction k with
  | zero =>
    have hzero := hcoeff 0
    simp only [coeff_add, coeff_smul, coeff_zero, coeff_create, coeff_annihilate,
      Finsupp.single_eq_same, zero_add, Nat.lt_irrefl,
      ite_false, smul_zero, add_zero] at hzero
    rw [← Finsupp.single_add] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (sqrtC_ne_zero (m := 1) (by decide))
  | succ k ih =>
    have hn : 0 < 2 * k + 2 := by omega
    have hsub : Finsupp.single () (2 * k + 2) - Finsupp.single () 1 =
        Finsupp.single () (2 * k + 1) := by
      ext
      simp
    have hadd : Finsupp.single () (2 * k + 2) + Finsupp.single () 1 =
        Finsupp.single () (2 * (k + 1) + 1) := by
      rw [← Finsupp.single_add]
      congr 1
    have hs := hcoeff (2 * k + 2)
    simp only [coeff_add, coeff_smul, coeff_zero, coeff_create, coeff_annihilate,
      Finsupp.single_eq_same, hn, ite_true, hadd, hsub, ih, smul_zero, add_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_left (sqrtC_ne_zero (by omega))

end Coelestis.AMOPhysics
