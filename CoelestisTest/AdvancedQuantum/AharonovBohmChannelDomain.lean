import Coelestis.AdvancedQuantum.AharonovBohmChannelDomain

/-! Non-vacuity witnesses and known answers for the channel classification at the puncture
(QA-11.8; unnumbered `ab_channel_limit_point_circle`, `ab_channel_regular_form_domain`,
`ab_channel_form_symmetric`). -/

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.AdvancedQuantum

theorem abTest_half_nonint : ∀ n : ℤ, (n : ℝ) ≠ 1 / 2 := by
  intro n hn
  have h : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h' : 2 * n = 1 := by exact_mod_cast h
  omega

theorem abTest_threeHalves_nonint : ∀ n : ℤ, (n : ℝ) ≠ 3 / 2 := by
  intro n hn
  have h : ((2 * n : ℤ) : ℝ) = 3 := by push_cast; linarith
  have h' : 2 * n = 3 := by exact_mod_cast h
  omega

/-- Known answer (`ab_channel_limit_point_circle`, `ν = 1/2`, `k = 1`): the order is limit circle at `0`, so the
irregular solution `J_{−1/2}` is square-integrable near the puncture. -/
theorem abTestLimitCircle_half :
    IntegrableOn (fun r => r * abBesselSeries (-(1 / 2)) 1 r ^ 2) (Ioc 0 1) :=
  (ab_channel_limit_point_circle (1 / 2) 1 (by norm_num) abTest_half_nonint one_pos).2.2.1.2
    (by norm_num)

/-- Known answer (`ab_channel_limit_point_circle`, `ν = 3/2`, `k = 1`): limit point at `0`; `J_{−3/2}` is not
square-integrable near the puncture, while the regular `J_{3/2}` is. -/
theorem abTestLimitPoint_threeHalves :
    ¬ IntegrableOn (fun r => r * abBesselSeries (-(3 / 2)) 1 r ^ 2) (Ioc 0 1) ∧
      IntegrableOn (fun r => r * abBesselSeries (3 / 2) 1 r ^ 2) (Ioc 0 1) := by
  have h := ab_channel_limit_point_circle (3 / 2) 1 (by norm_num) abTest_threeHalves_nonint
    one_pos
  obtain ⟨-, hD, hD2, hR, -, -⟩ := ab_bessel_series_regular (3 / 2) 1 (by norm_num) one_pos
  refine ⟨fun hI => by have := h.2.2.1.1 hI; norm_num at this, ?_⟩
  exact (h.2.2.2.2 (by norm_num) _ hD hD2 hR).2 ⟨1, fun r _ => (one_mul _).symm⟩

/-- Known answer (QA-11.8, half flux): `⌊1/2⌋ = 0`, so channel `m = 0` is limit circle and
channel `m = 2` is limit point. -/
theorem abTestChannels_half :
    (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic |((0 : ℤ) : ℝ) - 1 / 2| f r = 1 ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) ∧
    ¬ (∀ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) →
      (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) →
      (∀ r, 0 < r → abRadialKinetic |((2 : ℤ) : ℝ) - 1 / 2| f r = 1 ^ 2 * r ^ 2 * f r) →
      IntegrableOn (fun r => r * f r ^ 2) (Ioc 0 1)) := by
  have hfl : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
  have hα : ∀ n : ℤ, (n : ℝ) ≠ 1 / 2 := abTest_half_nonint
  refine ⟨(ab_flux_limit_circle_channels (1 / 2) hα 0 1 one_pos).2 (Or.inl hfl.symm), ?_⟩
  rw [ab_flux_limit_circle_channels (1 / 2) hα 2 1 one_pos, hfl]
  omega

/-- Known answer (`ab_channel_regular_form_domain`, `ν = 1/2`, `k = 1`): the regular solution itself vanishes at the
puncture and has finite energy form. -/
theorem abTestFormDomain_half :
    Tendsto (abBesselSeries (1 / 2) 1) (𝓝[>] 0) (𝓝 0) ∧
      IntegrableOn (fun r => r * deriv (abBesselSeries (1 / 2) 1) r ^ 2 +
        (1 / 2) ^ 2 * (abBesselSeries (1 / 2) 1 r ^ 2 / r)) (Ioc 0 1) := by
  obtain ⟨-, hD, hD2, hR, -, -⟩ := ab_bessel_series_regular (1 / 2) 1 (by norm_num) one_pos
  have h := ab_channel_regular_form_domain (1 / 2) 1 (by norm_num) abTest_half_nonint one_pos _
    hD hD2 hR
  have hc : ∃ c : ℝ, ∀ r, 0 < r → abBesselSeries (1 / 2) 1 r = c * abBesselSeries (1 / 2) 1 r :=
    ⟨1, fun r _ => (one_mul _).symm⟩
  exact ⟨h.2.1.2 hc, h.2.2.2.2 hc⟩

/-- Witness (`ab_channel_form_symmetric`): `u(r) = (r − 1)(2 − r)` on `[1, 2]` meets the hypotheses, so its form
`⟨τ_0 u, u⟩` is nonnegative. -/
theorem abTestSymmetric_witness :
    0 ≤ ∫ r in (1 : ℝ)..2, abRadialKinetic 0 (fun x => (x - 1) * (2 - x)) r / r ^ 2 *
      ((r - 1) * (2 - r)) * r := by
  have hu : ContDiff ℝ 2 fun x : ℝ => (x - 1) * (2 - x) := by fun_prop
  exact (ab_channel_form_symmetric 0 1 2 one_pos (by norm_num) _ _ hu hu (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2

end Coelestis.AdvancedQuantum
