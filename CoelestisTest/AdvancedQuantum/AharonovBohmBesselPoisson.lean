import Coelestis.AdvancedQuantum.AharonovBohmBesselPoisson

/-! Non-vacuity witnesses and known answers for Poisson's integral and order zero
(QA-11.3–QA-11.4). -/

set_option autoImplicit false

open Set
open scoped Nat

namespace Coelestis.AdvancedQuantum

/-- Known answer: `J₀(0) = 1`; the order-zero series takes the value `1` at the origin. -/
theorem abTestPoisson_J0_zero (k : ℝ) : abBesselSeries 0 k 0 = 1 := by
  unfold abBesselSeries
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have hpos : (0 : ℝ) < 2 * (n : ℝ) + 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    rw [mul_zero, zero_div, Real.zero_rpow hpos.ne']
    simp

/-- Non-vacuity at integer flux: the hypotheses of QA-11.3 at order `0` hold together for the
order-zero series (nonzero, bounded, solving the radial equation). -/
theorem abTestPoisson_order_zero_witness (k : ℝ) (hk : 0 < k) :
    (∀ r, 0 < r → abRadialKinetic 0 (abBesselSeries 0 k) r =
      k ^ 2 * r ^ 2 * abBesselSeries 0 k r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |abBesselSeries 0 k r| ≤ C) ∧
    (∃ r, 0 < r ∧ abBesselSeries 0 k r ≠ 0) := by
  obtain ⟨-, -, -, hR, hB, hne⟩ := abBesselSeries_regular_of_nonneg 0 k le_rfl hk
  exact ⟨hR, hB, hne⟩

/-- Known answer: at order `1/2` Poisson's integral gives
`J_{1/2}(x) = 2 (x/2)^{1/2} sin x / (√π x)` (that is `√(2/(πx)) sin x`). -/
theorem abTestPoisson_half (x : ℝ) (hx : 0 < x) :
    abBesselSeries (1 / 2) 1 x = 2 * (x / 2) ^ (1 / 2 : ℝ) / Real.sqrt Real.pi *
      (Real.sin x / x) := by
  rw [abBesselSeries_poisson (1 / 2) 1 x (by norm_num) one_pos hx]
  have hw : ∀ t : ℝ, (1 - t ^ 2) ^ ((1 : ℝ) / 2 - 1 / 2) * Real.cos (1 * x * t) =
      Real.cos (x * t) := fun t => by
    rw [sub_self, Real.rpow_zero, one_mul, one_mul]
  simp only [hw]
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hx.ne', integral_cos,
    mul_zero, Real.sin_zero, sub_zero, mul_one, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num,
    Real.Gamma_one, one_mul, smul_eq_mul]
  field_simp

end Coelestis.AdvancedQuantum
