import Coelestis.Elasticity.PeierlsLorentzianFourier
import Mathlib

/-!
# EA-10 · Poisson summation for the sampled Lorentzian core

Normalize distance by the lattice spacing, so w is the positive
core-width to lattice-spacing ratio. The Lorentzian density decays
quadratically and its reciprocal-space values are exactly geometric.
Mathlib's Poisson summation theorem identifies the actual lattice sum
with its exponential Fourier harmonics for every lattice offset.
The microscopic identification of the misfit energy with this core
density is a separate physical step.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Asymptotics Filter TopologicalSpace
open scoped FourierTransform

/-- The periodized core is the Fourier series with exponential reciprocal coefficients. -/
theorem pn_lorentzian_periodization (w : ℝ) (hw : 0 < w) (x : ℝ) :
    (∑' n : ℤ, pnLorentzianSlope w (x + n)) =
      ∑' n : ℤ, (Real.exp (-(2 * Real.pi * w) * |(n : ℝ)|) : ℂ) *
        AddCircle.fourier n (x : UnitAddCircle) := by
  have hCont : Continuous (pnLorentzianSlope w) := by
    unfold pnLorentzianSlope
    apply Complex.continuous_ofReal.comp
    have hDen : Continuous (fun x : ℝ => Real.pi * (w ^ 2 + x ^ 2)) :=
      continuous_const.mul (continuous_const.add (continuous_id.pow 2))
    exact continuous_const.div hDen fun x =>
      (mul_pos Real.pi_pos (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg x))).ne'
  have hDecay : IsBigO (cocompact ℝ) (pnLorentzianSlope w)
      (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    apply IsBigO.of_bound (w / Real.pi)
    have hNonzero : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
      rw [cocompact_eq_atBot_atTop, eventually_sup]
      exact ⟨(eventually_lt_atBot 0).mono fun _ ht => ht.ne,
        (eventually_gt_atTop 0).mono fun _ ht => ht.ne'⟩
    filter_upwards [hNonzero] with t ht
    rw [pnLorentzianSlope, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.rpow_neg (abs_nonneg t), Real.rpow_two, sq_abs,
      Real.norm_of_nonneg (by positivity)]
    calc
      w / (Real.pi * (w ^ 2 + t ^ 2)) ≤ w / (Real.pi * t ^ 2) := by
        apply div_le_div_of_nonneg_left hw.le (by positivity)
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg w]) Real.pi_pos.le
      _ = (w / Real.pi) * (t ^ 2)⁻¹ := by rw [div_eq_mul_inv, mul_inv_rev]; ring
  have hSummable : Summable (fun n : ℤ => 𝓕 (pnLorentzianSlope w) n) := by
    rw [pn_lorentzian_fourier w hw, summable_int_iff_summable_nat_and_neg]
    let r : ℂ := (Real.exp (-(2 * Real.pi * w)) : ℝ)
    have hr : ‖r‖ < 1 := by
      dsimp [r]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      have h : 0 < 2 * Real.pi * w := by positivity
      linarith
    have hGeom := summable_geometric_of_norm_lt_one hr
    have hPos (n : ℕ) :
        r ^ n = (Real.exp (-(2 * Real.pi * w) * |(n : ℝ)|) : ℂ) := by
      simp only [r, ← Complex.ofReal_pow, ← Real.exp_natCast_mul,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      congr 2
      ring
    constructor
    · exact hGeom.congr fun n => by simpa only [Int.cast_natCast] using hPos n
    · exact hGeom.congr fun n => by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg] using hPos n
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hCont
    (by norm_num : (1 : ℝ) < 2) hDecay hSummable x
  simpa only [pn_lorentzian_fourier w hw] using h

end Coelestis.Elasticity
