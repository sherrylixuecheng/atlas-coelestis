import Mathlib

/-!
# Rice-current flux for nested rectangular contours (EA-23)

For a continuous planar current, assume the classical derivative exists in
the four open rectangles covering the rectangular frame between contours.
Assume its supplied divergence is zero on the frame. The rectangle divergence
theorem and cancellation of oriented interior edges give equal fluxes on
the two boundaries. For a Rice current these hypotheses isolate the contour
step from local elasticity. General curved contours and a discontinuous
crack-face current require a separate slit-domain treatment.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Set MeasureTheory

/-- Outward normal flux around a rectangle, with positive orientation. -/
noncomputable def riceRectangleFlux (P Q : ℝ × ℝ → ℝ) (a b : ℝ × ℝ) : ℝ :=
  (((∫ x in a.1..b.1, Q (x, b.2)) - ∫ x in a.1..b.1, Q (x, a.2)) +
    ∫ y in a.2..b.2, P (b.1, y)) - ∫ y in a.2..b.2, P (a.1, y)

/-- An inner and an outer rectangular contour carry the same flux across a divergence-free frame. -/
theorem rice_nested_rectangle_flux (P Q : ℝ × ℝ → ℝ)
    (dP dQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (a b c d : ℝ × ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hP : Continuous P) (hQ : Continuous Q)
    (hDiff : ∀ x ∈ Icc a d, (x.1 ≤ b.1 ∨ c.1 ≤ x.1 ∨ x.2 ≤ b.2 ∨ c.2 ≤ x.2) →
      HasFDerivAt P (dP x) x ∧ HasFDerivAt Q (dQ x) x ∧
      dP x (1, 0) + dQ x (0, 1) = 0) :
    riceRectangleFlux P Q a d = riceRectangleFlux P Q b c := by
  have fluxZero (p q : ℝ × ℝ) (hpq : p ≤ q) (hap : a ≤ p) (hqd : q ≤ d)
      (hSide : p.1 ≥ c.1 ∨ q.1 ≤ b.1 ∨ p.2 ≥ c.2 ∨ q.2 ≤ b.2) :
      riceRectangleFlux P Q p q = 0 := by
    have hFrame (x : ℝ × ℝ) (hx : x ∈ Icc p q) :=
      hDiff x ⟨hap.trans hx.1, hx.2.trans hqd⟩ (by
        rcases hSide with h | h | h | h
        · exact Or.inr (Or.inl (h.trans hx.1.1))
        · exact Or.inl (hx.2.1.trans h)
        · exact Or.inr (Or.inr (Or.inr (h.trans hx.1.2)))
        · exact Or.inr (Or.inr (Or.inl (hx.2.2.trans h))))
    have hClosed (x : ℝ × ℝ) (hx : x ∈ Ioo p.1 q.1 ×ˢ Ioo p.2 q.2) :
        x ∈ Icc p q := ⟨⟨hx.1.1.le, hx.2.1.le⟩, ⟨hx.1.2.le, hx.2.2.le⟩⟩
    have hDivergence : EqOn (fun x => dP x (1, 0) + dQ x (0, 1))
        (fun _ => (0 : ℝ)) (Icc p q) :=
      fun x hx => (hFrame x hx).2.2
    have hi : IntegrableOn (fun x => dP x (1, 0) + dQ x (0, 1)) (Icc p q) :=
      (integrableOn_congr_fun hDivergence measurableSet_Icc).mpr (by simp)
    have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le P Q dP dQ p q hpq
      hP.continuousOn hQ.continuousOn (fun x hx => (hFrame x (hClosed x hx)).1)
      (fun x hx => (hFrame x (hClosed x hx)).2.1) hi
    rw [setIntegral_congr_fun measurableSet_Icc hDivergence] at h
    simpa [riceRectangleFlux] using h.symm
  have bottom := fluxZero a (d.1, b.2) ⟨(hab.trans (hbc.trans hcd)).1, hab.2⟩
    le_rfl ⟨le_rfl, (hbc.trans hcd).2⟩ (Or.inr (Or.inr (Or.inr le_rfl)))
  have top := fluxZero (a.1, c.2) d ⟨(hab.trans (hbc.trans hcd)).1, hcd.2⟩
    ⟨le_rfl, (hab.trans hbc).2⟩ le_rfl (Or.inr (Or.inr (Or.inl le_rfl)))
  have left := fluxZero (a.1, b.2) (b.1, c.2) ⟨hab.1, hbc.2⟩
    ⟨le_rfl, hab.2⟩ ⟨(hbc.trans hcd).1, hcd.2⟩ (Or.inr (Or.inl le_rfl))
  have right := fluxZero (c.1, b.2) (d.1, c.2) ⟨hcd.1, hbc.2⟩
    ⟨(hab.trans hbc).1, hab.2⟩ ⟨le_rfl, hcd.2⟩ (Or.inl le_rfl)
  have intervalSplit (F : ℝ → ℝ) (hF : Continuous F) (u v w z : ℝ) :
      (∫ t in u..z, F t) = (∫ t in u..v, F t) + (∫ t in v..w, F t) +
        ∫ t in w..z, F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable u v)
      (hF.intervalIntegrable v w), intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable u w) (hF.intervalIntegrable w z)]
  have horizontal (y : ℝ) := intervalSplit (fun x => Q (x, y))
    (hQ.comp (continuous_id.prodMk continuous_const)) a.1 b.1 c.1 d.1
  have vertical (x : ℝ) := intervalSplit (fun y => P (x, y))
    (hP.comp (continuous_const.prodMk continuous_id)) a.2 b.2 c.2 d.2
  unfold riceRectangleFlux at bottom top left right ⊢
  dsimp only at bottom top left right
  linarith only [bottom, top, left, right, horizontal b.2, horizontal c.2,
    vertical a.1, vertical d.1]

end Coelestis.Elasticity
