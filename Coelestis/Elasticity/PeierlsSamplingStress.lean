import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Exponential Peierls stress bound from a supplied periodization (extends EA-10)

The input energy is the closed Poisson-kernel profile for a periodized
Lorentzian with sampling period b and width w. Its Fourier ratio is
q = exp(-2πw/b). Differentiating the supplied profile gives the stress,
and for q ≤ 1/2 the exact denominator is bounded below by 1/16
after squaring. We obtain a uniform stress bound over all offsets.
Deriving the sampling identity from the continuum core remains separate.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The dimensionless exponential ratio of the sampled-core harmonics. -/
noncomputable def pnSamplingRatio (b w : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * w / b))

/-- The displacement-dependent denominator of a periodized Lorentzian. -/
noncomputable def pnSamplingDenom (q k x : ℝ) : ℝ :=
  1 - 2 * q * Real.cos (k * x) + q ^ 2

/-- Differentiate the periodized core and bound the stress uniformly in the offset. -/
theorem pn_sampled_stress_bound (b w A x : ℝ) (hb : 0 < b)
    (hq : pnSamplingRatio b w ≤ 1 / 2) :
    ∃ σ : ℝ,
      HasDerivAt (fun y => (A * (1 - pnSamplingRatio b w ^ 2)) /
          pnSamplingDenom (pnSamplingRatio b w) (2 * Real.pi / b) y) σ x ∧
        |σ| ≤ 32 * |A| * (2 * Real.pi / b) * pnSamplingRatio b w := by
  let q := pnSamplingRatio b w
  let k := 2 * Real.pi / b
  have hqpos : 0 < q := Real.exp_pos _
  have hhalf : q ≤ 1 / 2 := hq
  have hk : 0 < k := by dsimp [k]; positivity
  have hcos : Real.cos (k * x) ≤ 1 := Real.cos_le_one _
  have hden : 1 / 4 ≤ pnSamplingDenom q k x := by
    unfold pnSamplingDenom
    nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr hcos),
      mul_nonneg (sub_nonneg.mpr hhalf) (show 0 ≤ 3 / 2 - q by linarith)]
  have hdenpos : 0 < pnSamplingDenom q k x := by linarith
  have hdenDeriv : HasDerivAt (pnSamplingDenom q k)
      (2 * q * k * Real.sin (k * x)) x := by
    unfold pnSamplingDenom
    have hc := ((hasDerivAt_id x).const_mul k).cos
    convert ((hc.const_mul (2 * q)).const_sub 1).add_const (q ^ 2) using 1 <;>
      simp only [id_eq, mul_one] <;> ring
  let σ := -(A * (1 - q ^ 2) * (2 * q * k * Real.sin (k * x))) /
    pnSamplingDenom q k x ^ 2
  refine ⟨σ, ?_, ?_⟩
  · convert (hasDerivAt_const x (A * (1 - q ^ 2))).div hdenDeriv hdenpos.ne' using 1
    dsimp [σ]
    ring
  · have hq2 : 0 ≤ 1 - q ^ 2 := by nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr hhalf)]
    have hsq : (1 / 16 : ℝ) ≤ pnSamplingDenom q k x ^ 2 :=
      (by norm_num : (1 / 4 : ℝ) ^ 2 = 1 / 16) ▸ pow_le_pow_left₀ (by norm_num) hden 2
    change |σ| ≤ 32 * |A| * k * q
    dsimp [σ]
    rw [abs_div, abs_neg, abs_mul, abs_mul A, abs_of_nonneg hq2,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q * k),
      abs_of_pos (sq_pos_of_ne_zero hdenpos.ne')]
    apply (div_le_iff₀ (sq_pos_of_ne_zero hdenpos.ne')).mpr
    calc
      _ ≤ |A| * (2 * q * k) := by
        have hunit : 1 - q ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
        have hsin := Real.abs_sin_le_one (k * x)
        have hfirst := mul_le_mul_of_nonneg_left hunit (abs_nonneg A)
        have hsecond := mul_le_mul_of_nonneg_left hsin
          (show 0 ≤ 2 * q * k by positivity)
        simpa using mul_le_mul hfirst (by simpa using hsecond)
          (show 0 ≤ 2 * q * k * |Real.sin (k * x)| by positivity) (by positivity)
      _ = (32 * |A| * k * q) * (1 / 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end Coelestis.Elasticity
