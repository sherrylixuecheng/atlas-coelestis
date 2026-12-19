import Coelestis.SoftMatter.PercusYevickBaxterCore

/-!
# PS-21 · Baxter hard-core factor from its integral differential equation

At diameter one, the hard-core total correlation equals −1. In the
Baxter equation this makes the weighted correlation affine across the
entire factor-support interval. Assuming that reduced Baxter equation,
the moment coefficients are constant in the core, so the boundary
condition q(1)=0 determines the factor by integration. The convolution
factorization of the original Ornstein–Zernike equation is still assumed.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- The hard-core Baxter differential equation forces the quadratic factor
and fixes its two coefficients for packing fraction below one. -/
theorem percusYevick_baxter_factor_from_core_ode (η : ℝ) (hη : η < 1)
    (q : ℝ → ℝ) (hq : Continuous q) (hEnd : q 1 = 0)
    (hEq : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt q (r - 12 * η * (∫ x in (0 : ℝ)..1, (r - x) * q x)) r) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
      q r = percusYevickBaxterFactor ((1 + 2 * η) / (1 - η) ^ 2)
        (-(3 * η) / (2 * (1 - η) ^ 2)) r := by
  let a := 1 - 12 * η * (∫ x in (0 : ℝ)..1, q x)
  let b := 12 * η * (∫ x in (0 : ℝ)..1, x * q x)
  have hMoment (r : ℝ) :
      (∫ x in (0 : ℝ)..1, (r - x) * q x) =
        r * (∫ x in (0 : ℝ)..1, q x) - (∫ x in (0 : ℝ)..1, x * q x) := by
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub ((hq.const_mul r).intervalIntegrable _ _)
      ((continuous_id'.fun_mul hq).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hPoly (r : ℝ) :
      HasDerivAt (percusYevickBaxterFactor a b) (a * r + b) r := by
    unfold percusYevickBaxterFactor
    refine (((((hasDerivAt_id' r).pow 2).sub_const 1).const_mul a).div_const 2
      |>.add (((hasDerivAt_id' r).sub_const 1).const_mul b)).congr_deriv ?_
    norm_num <;> ring
  have hFactor (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      q r = percusYevickBaxterFactor a b r := by
    have hd (x : ℝ) (hx : x ∈ Set.uIcc r 1) :
        HasDerivAt (fun y => q y - percusYevickBaxterFactor a b y) 0 x := by
      rw [Set.uIcc_of_le hr.2] at hx
      have h := hEq x ⟨hr.1.trans hx.1, hx.2⟩
      rw [hMoment] at h
      convert h.sub (hPoly x) using 1
      dsimp [a, b]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_const.intervalIntegrable r 1)
    have hPolyEnd : percusYevickBaxterFactor a b 1 = 0 := by
      simp [percusYevickBaxterFactor]
    rw [intervalIntegral.integral_zero, hEnd, hPolyEnd, sub_self] at h
    linarith only [h]
  have hOn (r : ℝ) (hr : r ∈ Set.uIcc (0 : ℝ) 1) :
      q r = percusYevickBaxterFactor a b r := by
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact hFactor r hr
  have ha : a = 1 - 12 * η * (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor a b r) := by
    change 1 - 12 * η * (∫ r in (0 : ℝ)..1, q r) = _
    rw [intervalIntegral.integral_congr hOn]
  have hb : b = 12 * η * (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor a b r) := by
    change 12 * η * (∫ r in (0 : ℝ)..1, r * q r) = _
    rw [intervalIntegral.integral_congr (fun r hr => congrArg (fun y => r * y) (hOn r hr))]
  obtain ⟨ha', hb'⟩ := percusYevick_baxter_coefficients η a b hη ha hb
  intro r hr
  rw [← ha', ← hb']
  exact hFactor r hr

end Coelestis.SoftMatter
