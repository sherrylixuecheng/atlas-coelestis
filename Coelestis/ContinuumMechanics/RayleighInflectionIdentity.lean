import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# FL-10 · Rayleigh necessity from the imaginary energy identity

A nontrivial inviscid normal mode in a bounded planar channel vanishes at the
two walls. Its phase speed has nonzero imaginary part. The imaginary
Rayleigh identity obtained after integration by parts requires the weighted
curvature integral to vanish. The weight is the squared mode amplitude
divided by the squared distance from local stream speed to phase speed.
If the continuous curvature never vanishes in the channel, it has a strict
sign there. The positive weight at an interior point then contradicts the
identity. The imaginary identity is an explicit premise; its derivation from
the linearized Euler boundary-value problem is outside the theorem.
-/

namespace Coelestis.ContinuumMechanics

open Set MeasureTheory

/-- The imaginary Rayleigh identity for a nonzero mode forces a zero of the
curvature in the open channel. Here `curv` represents the stream's second
derivative; only its continuity is needed for this final argument. -/
theorem rayleigh_inflection_of_imaginary_identity {a b cr ci : ℝ}
    (hab : a < b) (hci : ci ≠ 0) (U curv : ℝ → ℝ) (φ : ℝ → ℂ)
    (hU : ContinuousOn U (Icc a b)) (hcurv : ContinuousOn curv (Icc a b))
    (hφ : ContinuousOn φ (Icc a b)) (hφb : φ b = 0)
    (hmode : ∃ x ∈ Ioo a b, φ x ≠ 0)
    (himag : (∫ x in a..b, curv x * (‖φ x‖ ^ 2 / ((U x - cr) ^ 2 + ci ^ 2))) = 0) :
    ∃ x ∈ Ioo a b, curv x = 0 := by
  by_contra! hnz
  obtain ⟨x₀, hx₀, hφ₀⟩ := hmode
  let w (x : ℝ) := ‖φ x‖ ^ 2 / ((U x - cr) ^ 2 + ci ^ 2)
  have hden (x : ℝ) : 0 < (U x - cr) ^ 2 + ci ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hci)
  have hw : ContinuousOn w (Icc a b) :=
    (hφ.norm.pow 2).div (((hU.sub continuousOn_const).pow 2).add continuousOn_const)
      (fun x _ => (hden x).ne')
  have hw_nonneg (x : ℝ) : 0 ≤ w x := div_nonneg (sq_nonneg _) (hden x).le
  have hw_pos : 0 < w x₀ :=
    div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hφ₀)) (hden x₀)
  have hw_b : w b = 0 := by simp [w, hφb]
  have hposIntegral (g : ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
      (hpos : ∀ x ∈ Ioo a b, 0 < g x) : 0 < ∫ x in a..b, g x * w x := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (continuousOn_const (c := (0 : ℝ))) (hg.mul hw)
      (fun x hx => by
        rcases hx.2.lt_or_eq with hxb | rfl
        · exact mul_nonneg (hpos x ⟨hx.1, hxb⟩).le (hw_nonneg x)
        · simp [hw_b])
      ⟨x₀, Ioo_subset_Icc_self hx₀, mul_pos (hpos x₀ hx₀) hw_pos⟩
    simpa using hlt
  have hcont := hcurv.mono (Ioo_subset_Icc_self : Ioo a b ⊆ Icc a b)
  rcases (hnz x₀ hx₀).lt_or_gt with hneg | hpos
  · have hall (x : ℝ) (hx : x ∈ Ioo a b) : 0 < -curv x := by
      by_contra! h
      obtain ⟨z, hz, hzero⟩ :=
        isPreconnected_Ioo.intermediate_value hx₀ hx hcont ⟨hneg.le, by linarith⟩
      exact hnz z hz hzero
    have hc := hposIntegral (fun x => -curv x) hcurv.neg hall
    simp only [neg_mul, intervalIntegral.integral_neg] at hc
    simp [w, himag] at hc
  · have hall (x : ℝ) (hx : x ∈ Ioo a b) : 0 < curv x := by
      by_contra! h
      obtain ⟨z, hz, hzero⟩ :=
        isPreconnected_Ioo.intermediate_value hx hx₀ hcont ⟨h, hpos.le⟩
      exact hnz z hz hzero
    exact (lt_irrefl (0 : ℝ)) (by simpa [w, himag] using hposIntegral curv hcurv hall)

end Coelestis.ContinuumMechanics
