import Coelestis.AMOPhysics.FanoFixedWindow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# AM-28 · A flat-band frozen window with varying principal-value shift

The band is `[-1, 1]`, both couplings are unit constants, and the
discrete energy and drive are zero. The actual self-energy and
cross-drive principal values both equal `log (x + 1) - log (1 - x)`.
On `[-1/16, 1/16]` this shift has absolute value at most `1/4`,
so the normalized shift and asymmetry controls are both `1/(4π)`.
The actual normalized absorption has zero boundary value at the center.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

private theorem fixed_window_test_flat_pv (x : ℝ) (ha : -1 < x) (hb : x < 1) :
    fanoFiniteBandPV (-1) 1 x (fun _ => 1)
      (Real.log (x + 1) - Real.log (1 - x)) := by
  unfold fanoFiniteBandPV
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hl : (∫ u in (-1 : ℝ)..x - s, 1 / (x - u)) = ∫ u in s..x + 1, 1 / u := by
    simpa only [show x - (x + 1) = -1 by ring, sub_sub_cancel] using
      (intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => 1 / (x - u))
        (a := s) (b := x + 1) x).symm
  have hr : (∫ u in x + s..(1 : ℝ), 1 / (x - u)) = -(∫ u in s..1 - x, 1 / u) := by
    have hsub := intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => 1 / u)
      (a := x + s) (b := 1) x
    rw [show x + s - x = s by ring] at hsub
    rw [← hsub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    rw [show x - u = -(u - x) by ring, div_neg]
  rw [hl, hr, integral_one_div_of_pos hs (by linarith : 0 < x + 1),
    integral_one_div_of_pos hs (by linarith : 0 < 1 - x),
    Real.log_div (by linarith : x + 1 ≠ 0) hs.ne',
    Real.log_div (by linarith : 1 - x ≠ 0) hs.ne']
  ring

private theorem fixed_window_test_log_bound (t : ℝ)
    (hlo : 15 / 16 ≤ t) (hhi : t ≤ 17 / 16) : |Real.log t| ≤ 1 / 8 := by
  have ht : 0 < t := by linarith
  have hInv : t⁻¹ ≤ 9 / 8 := by
    rw [← one_div, div_le_iff₀ ht]
    linarith
  have hu := Real.log_le_sub_one_of_pos ht
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

example :
    let δ := (1 / 4 : ℝ) / Real.pi
    ∃ (L : ℝ → ℝ) (A : ℝ → ℝ → ℂ) (ψ : ℝ → ℝ → ℝ → ℂ),
      (∀ x ∈ Icc (-(1 / 16) : ℝ) (1 / 16),
        (∀ r : ℝ, 0 < r → Continuous (ψ x r) ∧
          ((x : ℂ) + (r : ℂ) * I) * A x r - (∫ u in (-1 : ℝ)..1, ψ x r u) = 0 ∧
          ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ x r u = A x r + 1) ∧
        Tendsto (fun r => -((∫ u in (-1 : ℝ)..1, ψ x r u).im) / Real.pi)
          (𝓝[>] 0) (𝓝 (L x)) ∧
        |L x - fanoProfile 0 (x / Real.pi)| ≤ (2 + δ) * (δ + δ)) ∧ L 0 = 0 := by
  intro δ
  let W := Icc (-(1 / 16) : ℝ) (1 / 16)
  let P (x : ℝ) := Real.log (x + 1) - Real.log (1 - x)
  have hcenter : 0 ∈ W := by norm_num [W]
  have hband : W ⊆ Ioo (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpv : ∀ x ∈ W, fanoFiniteBandPV (-1) 1 x (fun _ => 1) (P x) :=
    fun x hx => fixed_window_test_flat_pv x (hband hx).1 (hband hx).2
  have hP0 : P 0 = 0 := by simp [P]
  have hP : ∀ x ∈ W, |P x| ≤ 1 / 4 := by
    intro x hx
    have h₁ := fixed_window_test_log_bound (x + 1) (by linarith [hx.1]) (by linarith [hx.2])
    have h₂ := fixed_window_test_log_bound (1 - x) (by linarith [hx.2]) (by linarith [hx.1])
    have h := abs_add_le (Real.log (x + 1)) (-Real.log (1 - x))
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (by linarith)
  have hδ : δ * Real.pi = 1 / 4 := by
    dsimp [δ]
    field_simp [Real.pi_ne_zero]
  obtain ⟨L, A, ψ, hresp⟩ := fano_conditional_pv_fixed_window (-1) 1 0 0 0
    δ 0 δ ((1 / 16) / Real.pi) W (fun _ => 1) (fun _ => 1) P P
    hcenter hband continuous_const continuous_const (by simp) (by simp)
    (by simpa using hpv) (by simpa using hpv) (by norm_num)
    (fun x hx => by simpa [hδ, hP0] using hP x hx)
    (by simp)
    (fun x hx => by
      simp only [zero_add, mul_one, hP0, zero_div, sub_zero, abs_div,
        abs_of_pos Real.pi_pos]
      exact (div_le_div_iff_of_pos_right Real.pi_pos).2 (hP x hx))
    (fun x hx => by
      have h := abs_le.mpr ⟨hx.1, hx.2⟩
      have heq : ((1 / 16 : ℝ) / Real.pi) * Real.pi = 1 / 16 := by
        field_simp [Real.pi_ne_zero]
      simpa [hP0, heq] using h)
  refine ⟨L, A, ψ, fun x hx => ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using (hresp x hx).1
  · simpa using (hresp x hx).2.1
  · simpa [hP0] using (hresp x hx).2.2.2
  · simpa [hP0, fanoProfile] using (hresp 0 hcenter).2.2.1

end Coelestis.AMOPhysics
