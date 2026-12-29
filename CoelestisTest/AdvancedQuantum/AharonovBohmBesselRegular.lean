import Coelestis.AdvancedQuantum.AharonovBohmBesselRegular

/-! Non-vacuity witness and known answers for the Bessel-series regular solution (`ab_bessel_series_regular`–12). -/

set_option autoImplicit false

open Set
open scoped Nat

namespace Coelestis.AdvancedQuantum

/-- Non-vacuity: flux `1/2` is not an integer, so `ab_flux_channel_regular_exists` applies at `α = 1/2`. -/
theorem abTestBessel_half_not_int : ∀ n : ℤ, (n : ℝ) ≠ 1 / 2 := fun n h => by
  have h2 : (2 : ℝ) * n = 1 := by rw [h]; norm_num
  have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- Known answer: the series vanishes at the origin for every positive order (`J_ν(0) = 0`). -/
example (ν k : ℝ) (hν : 0 < ν) : abBesselSeries ν k 0 = 0 := by
  have h : ∀ n : ℕ, (-1 : ℝ) ^ n * (k * 0 / 2) ^ (2 * (n : ℝ) + ν) /
      ((n ! : ℝ) * Real.Gamma (n + ν + 1)) = 0 := fun n => by
    rw [mul_zero, zero_div, Real.zero_rpow (by positivity)]
    simp
  unfold abBesselSeries
  simp only [h, tsum_zero]

/-- Known answer: at order `1/2`, `k = 1`, the elementary regular profile `r^{−1/2} sin r` (`ab_half_flux_regular_unique`)
is a multiple of the Bessel series (`J_{1/2}(r) = √(2/(πr)) sin r`). -/
example : ∃ c : ℝ, ∀ r, 0 < r →
    r ^ (-(1 / 2) : ℝ) * Real.sin (1 * r) = c * abBesselSeries |((0 : ℤ) : ℝ) - 1 / 2| 1 r := by
  set ψ : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * Real.sin (1 * x) with hψ
  have hC : ContDiffOn ℝ 2 ψ (Ioi 0) := fun x hx =>
    ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).mul
      (Real.contDiff_sin.contDiffAt.comp x (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (deriv ψ) (Ioi 0) := hC.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hν : |((0 : ℤ) : ℝ) - 1 / 2| = 1 / 2 := by norm_num [abs_of_neg]
  refine (ab_flux_channel_regular_exists (1 / 2) abTestBessel_half_not_int 0 1 one_pos).2 ψ
    (fun r hr => (hC.differentiableOn (by norm_num) r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr))
    (fun r hr => (hD.differentiableOn (by norm_num) r hr).differentiableAt
      (isOpen_Ioi.mem_nhds hr))
    (fun r hr => by rw [hν, ab_radial_half_order 1 hr]) ⟨1, fun r hr hr1 => ?_⟩
  refine (ab_radial_half_order_origin_bound 1 hr).trans ?_
  rw [abs_one, one_mul]
  exact Real.rpow_le_one hr.le hr1 (by norm_num)

end Coelestis.AdvancedQuantum
