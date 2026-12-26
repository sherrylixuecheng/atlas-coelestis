import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# NP-04 · The integrated allowed beta rate for a massive electron

For total electron energy `E` between the rest energy `m` and the endpoint `E₀` (units `c = 1`),
the allowed spectrum without Coulomb distortion, recoil or neutrino mass is
`K √(E² − m²) E (E₀ − E)²`. For `m = 0` its integral is `K E₀⁵ / 30`. From
`E² − m² ≤ √(E² − m²) E ≤ E² − m²/2` the massive integral lies between two explicit polynomials,
and for `K > 0` and `0 < m ≤ E₀` it is strictly smaller than `K E₀⁵ / 30`.

Setting and assumptions: `0 ≤ m ≤ E₀` and a constant transition coefficient `K ≥ 0`. The spectrum
itself is an input. Not covered: the Fermi function, forbidden shape factors, recoil.

Proof sketch: compare integrands on `[m, E₀]` and integrate polynomials of degree four.

Catalogue id: NP-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- Integrated allowed rate for electron mass `m` and endpoint total energy `E₀`. -/
noncomputable def massiveBetaRate (K E₀ m : ℝ) : ℝ :=
  ∫ E in m..E₀, K * (Real.sqrt (E ^ 2 - m ^ 2) * E * (E₀ - E) ^ 2)

private theorem integral_quartic (a₀ a₁ a₂ a₃ a₄ s t : ℝ) :
    (∫ x in s..t, (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4)) =
      a₀ * (t - s) + a₁ * ((t ^ 2 - s ^ 2) / 2) + a₂ * ((t ^ 3 - s ^ 3) / 3) +
        a₃ * ((t ^ 4 - s ^ 4) / 4) + a₄ * ((t ^ 5 - s ^ 5) / 5) := by
  have hDer : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => a₀ * y + a₁ * (y ^ 2 / 2) + a₂ * (y ^ 3 / 3) + a₃ * (y ^ 4 / 4) +
        a₄ * (y ^ 5 / 5))
      (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) x := by
    intro x
    have h₁ := (hasDerivAt_id' x).const_mul a₀
    have h₂ := ((hasDerivAt_pow 2 x).div_const 2).const_mul a₁
    have h₃ := ((hasDerivAt_pow 3 x).div_const 3).const_mul a₂
    have h₄ := ((hasDerivAt_pow 4 x).div_const 4).const_mul a₃
    have h₅ := ((hasDerivAt_pow 5 x).div_const 5).const_mul a₄
    refine ((((h₁.fun_add h₂).fun_add h₃).fun_add h₄).fun_add h₅).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hCont : Continuous
      (fun x : ℝ => a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hDer x)
    (hCont.intervalIntegrable s t)]
  ring

/-- The comparison integral with `√(E² − m²) E` replaced by `E² − c m²`. -/
private theorem integral_comparison (K E₀ m c : ℝ) :
    (∫ E in m..E₀, K * ((E ^ 2 - c * m ^ 2) * (E₀ - E) ^ 2)) =
      K * (E₀ ^ 5 / 30 - (E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5) -
        c * m ^ 2 * (E₀ - m) ^ 3 / 3) := by
  have hExpand : (fun E : ℝ => K * ((E ^ 2 - c * m ^ 2) * (E₀ - E) ^ 2)) =
      fun E : ℝ => (-(K * c * m ^ 2 * E₀ ^ 2)) + (2 * K * c * m ^ 2 * E₀) * E +
        (K * E₀ ^ 2 - K * c * m ^ 2) * E ^ 2 + (-(2 * K * E₀)) * E ^ 3 + K * E ^ 4 := by
    funext E
    ring
  rw [hExpand, integral_quartic]
  ring

private theorem sqrt_mul_energy_bounds {m E : ℝ} (hm : 0 ≤ m) (hE : m ≤ E) :
    E ^ 2 - 1 * m ^ 2 ≤ Real.sqrt (E ^ 2 - m ^ 2) * E ∧
      Real.sqrt (E ^ 2 - m ^ 2) * E ≤ E ^ 2 - 1 / 2 * m ^ 2 := by
  have hE₀ : 0 ≤ E := hm.trans hE
  have hRad : 0 ≤ E ^ 2 - m ^ 2 := by nlinarith
  have hSq := Real.sq_sqrt hRad
  have hNonneg := Real.sqrt_nonneg (E ^ 2 - m ^ 2)
  have hLe : Real.sqrt (E ^ 2 - m ^ 2) ≤ E :=
    Real.sqrt_le_iff.mpr ⟨hE₀, by nlinarith [sq_nonneg m]⟩
  constructor
  · nlinarith [mul_nonneg hNonneg (sub_nonneg.mpr hLe)]
  · nlinarith [sq_nonneg (Real.sqrt (E ^ 2 - m ^ 2) - E)]

/-- Two-sided polynomial bounds for the massive allowed rate. -/
theorem massive_beta_rate_bounds {K E₀ m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (hEnd : m ≤ E₀) :
    K * (E₀ ^ 5 / 30 - (E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5) -
        1 * m ^ 2 * (E₀ - m) ^ 3 / 3) ≤ massiveBetaRate K E₀ m ∧
      massiveBetaRate K E₀ m ≤
        K * (E₀ ^ 5 / 30 - (E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5) -
          1 / 2 * m ^ 2 * (E₀ - m) ^ 3 / 3) := by
  have hRate : Continuous
      (fun E : ℝ => K * (Real.sqrt (E ^ 2 - m ^ 2) * E * (E₀ - E) ^ 2)) := by fun_prop
  have hPoly (c : ℝ) : Continuous
      (fun E : ℝ => K * ((E ^ 2 - c * m ^ 2) * (E₀ - E) ^ 2)) := by fun_prop
  constructor
  · rw [← integral_comparison K E₀ m 1]
    refine intervalIntegral.integral_mono_on hEnd ((hPoly 1).intervalIntegrable m E₀)
      (hRate.intervalIntegrable m E₀) (fun E hE => ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_mul_energy_bounds hm hE.1).1 (sq_nonneg _)) hK
  · rw [← integral_comparison K E₀ m (1 / 2)]
    refine intervalIntegral.integral_mono_on hEnd (hRate.intervalIntegrable m E₀)
      ((hPoly (1 / 2)).intervalIntegrable m E₀) (fun E hE => ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sqrt_mul_energy_bounds hm hE.1).2 (sq_nonneg _)) hK

/-- A nonzero electron mass makes the integrated rate strictly smaller than `K E₀⁵ / 30`. -/
theorem massive_beta_rate_lt_sargent {K E₀ m : ℝ} (hK : 0 < K) (hm : 0 < m) (hEnd : m ≤ E₀) :
    massiveBetaRate K E₀ m < K * E₀ ^ 5 / 30 := by
  have hUpper := (massive_beta_rate_bounds hK.le hm.le hEnd).2
  have hGap : 0 ≤ (E₀ - m) ^ 3 := pow_nonneg (sub_nonneg.mpr hEnd) 3
  have hQuad : 0 < E₀ ^ 2 / 3 - E₀ * m / 2 + m ^ 2 / 5 := by
    nlinarith [sq_nonneg (4 * E₀ - 3 * m), mul_pos hm hm]
  have hLoss : 0 < E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5 := by
    have h := mul_pos (pow_pos hm 3) hQuad
    linarith [show m ^ 3 * (E₀ ^ 2 / 3 - E₀ * m / 2 + m ^ 2 / 5) =
      E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5 by ring]
  have hTail : 0 ≤ 1 / 2 * m ^ 2 * (E₀ - m) ^ 3 / 3 := by positivity
  have hStrict : K * (E₀ ^ 5 / 30 - (E₀ ^ 2 * m ^ 3 / 3 - E₀ * m ^ 4 / 2 + m ^ 5 / 5) -
      1 / 2 * m ^ 2 * (E₀ - m) ^ 3 / 3) < K * (E₀ ^ 5 / 30) :=
    mul_lt_mul_of_pos_left (by linarith) hK
  calc
    _ ≤ _ := hUpper
    _ < K * (E₀ ^ 5 / 30) := hStrict
    _ = K * E₀ ^ 5 / 30 := by ring

end Coelestis.NuclearPhysics
