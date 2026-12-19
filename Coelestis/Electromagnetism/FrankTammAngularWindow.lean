import Coelestis.Electromagnetism.Cherenkov
import Mathlib

/-!
# EL-45 · Angular phase-matching integral for the Frank–Tamm spectrum

At fixed frequency, the direction cosine u is restricted to [-1,1]. The
transverse-current weight is 1-u² and the phase-matching centre is
a=c/(vn). Use a normalized rectangular approximate delta with half-width
w around a, clipped to the angular domain. Prove the full limit including
the endpoint a=1, where the weight vanishes, and the subthreshold region
a>1. Multiplication by the prescribed flux normalization recovers the
piecewise Frank–Tamm spectrum. Maxwell fields, the derivation of the
angular measure and flux normalization, and physical finite-track kernels
are outside this result.

Local proof author: GPT-6.2 Sol medium.
-/
set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter
open scoped Topology

/-- Rectangular phase-matching kernel applied to the transverse-current weight. -/
noncomputable def frankTammAngularWindow (a w : ℝ) : ℝ :=
  let lower := max (-1) (a - w)
  let upper := min 1 (a + w)
  if lower ≤ upper then (∫ u in lower..upper, 1 - u ^ 2) / (2 * w) else 0

private theorem frankTamm_weight_integral (a b : ℝ) :
    (∫ u in a..b, (1 : ℝ) - u ^ 2) = b - a - (b ^ 3 - a ^ 3) / 3 := by
  have hc : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hp : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable a b) (hp.intervalIntegrable a b),
    integral_pow 2]
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

/-- Away from cutoff on the emitting side, the finite-window error is exactly −w²/3. -/
theorem frankTamm_angular_window_interior (a w : ℝ) (hw : 0 < w)
    (hlo : -1 ≤ a - w) (hhi : a + w ≤ 1) :
    frankTammAngularWindow a w = 1 - a ^ 2 - w ^ 2 / 3 := by
  unfold frankTammAngularWindow
  rw [max_eq_right hlo, min_eq_right hhi, if_pos (show a - w ≤ a + w by linarith),
    frankTamm_weight_integral]
  field_simp [hw.ne']
  <;> ring

/-- The one-sided window converges to the physical angular factor for every positive phase centre. -/
theorem frankTamm_angular_window_limit (a : ℝ) (ha : 0 < a) :
    Tendsto (frankTammAngularWindow a) (𝓝[>] 0) (𝓝 (if a < 1 then 1 - a ^ 2 else 0)) := by
  have hpos : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), 0 < w :=
    self_mem_nhdsWithin
  by_cases hlt : a < 1
  · rw [if_pos hlt]
    have hc : Continuous (fun w : ℝ => 1 - a ^ 2 - w ^ 2 / 3) := by fun_prop
    have hlim : Tendsto (fun w : ℝ => 1 - a ^ 2 - w ^ 2 / 3) (𝓝[>] 0) (𝓝 (1 - a ^ 2)) := by
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    apply hlim.congr'
    have hwidth : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), w < min (a + 1) (1 - a) :=
      (eventually_lt_nhds (show (0 : ℝ) < min (a + 1) (1 - a) by
        exact lt_min (by linarith) (by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hpos, hwidth] with w hw hwb
    have hl := lt_of_lt_of_le hwb (min_le_left _ _)
    have hh := lt_of_lt_of_le hwb (min_le_right _ _)
    exact (frankTamm_angular_window_interior a w hw (by linarith) (by linarith)).symm
  · rw [if_neg hlt]
    rcases (le_of_not_gt hlt).eq_or_lt with rfl | hgt
    · have hc : Continuous (fun w : ℝ => w / 2 - w ^ 2 / 6) := by fun_prop
      have hlim : Tendsto (fun w : ℝ => w / 2 - w ^ 2 / 6) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      apply hlim.congr'
      have hwidth : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), w < 1 :=
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hpos, hwidth] with w hw hw1
      unfold frankTammAngularWindow
      rw [max_eq_right (show -1 ≤ 1 - w by linarith),
        min_eq_left (show (1 : ℝ) ≤ 1 + w by linarith),
        if_pos (show (1 : ℝ) - w ≤ 1 by linarith), frankTamm_weight_integral]
      field_simp [hw.ne']
      <;> ring
    · apply tendsto_const_nhds.congr'
      have hwidth : ∀ᶠ w : ℝ in 𝓝[>] (0 : ℝ), w < a - 1 :=
        (eventually_lt_nhds (sub_pos.mpr hgt)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hwidth] with w hw
      unfold frankTammAngularWindow
      have hn : ¬ max (-1) (a - w) ≤ min 1 (a + w) := by
        intro h
        have h1 := le_trans (le_max_right (-1) (a - w)) (le_trans h (min_le_left _ _))
        linarith
      rw [if_neg hn]

/-- The angular limit with a prescribed flux prefactor agrees with the piecewise spectrum. -/
theorem frankTamm_angular_spectrum_limit (q μ ω v c n : ℝ)
    (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    Tendsto (fun w => q ^ 2 * μ * ω / (4 * Real.pi) * frankTammAngularWindow (c / (v * n)) w)
      (𝓝[>] 0) (𝓝 (if c < v * n then frankTamm q μ ω v c n else 0)) := by
  have h := (tendsto_const_nhds (x := q ^ 2 * μ * ω / (4 * Real.pi))).mul
    (frankTamm_angular_window_limit (c / (v * n)) (div_pos hc (mul_pos hv hn)))
  have hiff : c / (v * n) < 1 ↔ c < v * n := by
    rw [div_lt_iff₀ (mul_pos hv hn), one_mul]
  by_cases hcrit : c < v * n
  · simpa [hcrit, hiff.mpr hcrit, frankTamm, div_pow, mul_pow] using h
  · have hratio : ¬ c / (v * n) < 1 := fun hr => hcrit (hiff.mp hr)
    simpa [hcrit, hratio] using h

end Coelestis.Electromagnetism
