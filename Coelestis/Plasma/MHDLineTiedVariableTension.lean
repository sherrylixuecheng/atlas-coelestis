import Mathlib

/-!
# PL-10 · Inhomogeneous line-tied magnetic tension

For a scalar transverse displacement, the tension operator is
the negative derivative of T(x) times its derivative. Fixed endpoint
displacement removes the boundary power term. Nonnegative tension
then gives nonnegative energy on this line-tied domain and rules out
a real growing mode with positive mass norm. This scalar reduction
does not cover three-dimensional equilibria with pressure or current
terms.
-/

set_option autoImplicit false
open MeasureTheory Set intervalIntegral

namespace Coelestis.Plasma

theorem mhd_line_tied_tension_energy (L : ℝ) (T u du A : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hA : ∀ x, HasDerivAt (fun y => T y * du y) (A x) x)
    (hT : Continuous T) (hdu : Continuous du) (hAc : Continuous A)
    (h₀ : u 0 = 0) (hL : u L = 0) :
    (∫ x in (0 : ℝ)..L, -(u x * A x)) = ∫ x in (0 : ℝ)..L, T x * du x ^ 2 := by
  let F (x : ℝ) := T x * du x ^ 2 + u x * A x
  have hF : Continuous F := by
    have hucont : Continuous u := continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)
    unfold F
    fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => u y * (T y * du y)) (F x) x := by
    apply ((hu x).mul (hA x)).congr_deriv
    unfold F
    ring
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hF.intervalIntegrable 0 L)
  simp only [hL, h₀, zero_mul, sub_zero] at h
  have ht : Continuous (fun x => T x * du x ^ 2) := by fun_prop
  have hU : Continuous (fun x => u x * A x) := by
    exact (continuous_iff_continuousAt.mpr (fun x => (hu x).continuousAt)).mul hAc
  simp only [F, intervalIntegral.integral_add (ht.intervalIntegrable _ _)
    (hU.intervalIntegrable _ _)] at h
  rw [intervalIntegral.integral_neg]
  linarith

theorem mhd_line_tied_no_real_growth (L growth : ℝ) (hL : 0 ≤ L)
    (T ρ u du A : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hA : ∀ x, HasDerivAt (fun y => T y * du y) (A x) x)
    (hT : Continuous T) (hdu : Continuous du) (hAc : Continuous A)
    (h₀ : u 0 = 0) (h₁ : u L = 0) (hTpos : ∀ x ∈ Icc 0 L, 0 ≤ T x)
    (hMass : 0 < ∫ x in (0 : ℝ)..L, ρ x * u x ^ 2)
    (hMode : ∀ x, A x = growth ^ 2 * ρ x * u x) :
    growth = 0 := by
  have hE := mhd_line_tied_tension_energy L T u du A hu hA hT hdu hAc h₀ h₁
  simp_rw [hMode, show ∀ x, -(u x * (growth ^ 2 * ρ x * u x)) =
      -(growth ^ 2) * (ρ x * u x ^ 2) by intro x; ring, intervalIntegral.integral_const_mul] at hE
  have hPos : 0 ≤ ∫ x in (0 : ℝ)..L, T x * du x ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun x hx => mul_nonneg (hTpos x hx) (sq_nonneg _))
  by_contra hgrowth
  have hNeg : -(growth ^ 2) * (∫ x in (0 : ℝ)..L, ρ x * u x ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hgrowth)) hMass
  exact (not_lt_of_ge hPos) (hE ▸ hNeg)

end Coelestis.Plasma
