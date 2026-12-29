import Coelestis.QuantumFieldTheory.GoldstoneRadialQuartic

/-!
# QF-11 · A classical radial quartic with an explicit linear source

An external source matched to a proposed displacement outside the
zero-source vacuum sphere gives a unique global minimizer. The exact
energy difference is the sum of a radial norm penalty and a positive
squared displacement. The Hessian gains an isotropic curvature
`4 λ (‖v‖² - r²)` in addition to the rank-one radial term.
The result concerns classical field values and their local curvatures.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped RealInnerProductSpace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial quartic potential with an added linear source term. -/
noncomputable def goldstoneTiltedQuartic (coupling r : ℝ) (h x : E) : ℝ :=
  goldstoneRadialQuartic coupling r x - ⟪h, x⟫_ℝ

/-- Matching the source to the proposed displacement gives an exact completed-square gap. -/
theorem goldstone_tilted_quartic_energy_gap (coupling r : ℝ) (h v x : E)
    (hSource : h = (4 * coupling * (‖v‖ ^ 2 - r ^ 2)) • v) :
    goldstoneTiltedQuartic coupling r h x - goldstoneTiltedQuartic coupling r h v =
      coupling * (‖x‖ ^ 2 - ‖v‖ ^ 2) ^ 2 + (2 * coupling * (‖v‖ ^ 2 - r ^ 2)) * ‖x - v‖ ^ 2 := by
  simp only [goldstoneTiltedQuartic, goldstoneRadialQuartic, hSource,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_sq_real x v,
    real_inner_comm x v]
  ring

/-- A matched source beyond the unperturbed radius selects exactly one minimizer. -/
theorem goldstone_tilted_quartic_strict_min (coupling r : ℝ) (h v : E)
    (hCoupling : 0 < coupling) (hRadius : r ^ 2 < ‖v‖ ^ 2)
    (hSource : h = (4 * coupling * (‖v‖ ^ 2 - r ^ 2)) • v) :
    ∀ x : E, x ≠ v → goldstoneTiltedQuartic coupling r h v < goldstoneTiltedQuartic coupling r h x := by
  intro x hx
  apply sub_pos.mp
  rw [goldstone_tilted_quartic_energy_gap coupling r h v x hSource]
  have hMass : 0 < 2 * coupling * (‖v‖ ^ 2 - r ^ 2) :=
    mul_pos (by positivity) (sub_pos.mpr hRadius)
  have hDist : 0 < ‖x - v‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  exact add_pos_of_nonneg_of_pos (mul_nonneg hCoupling.le (sq_nonneg _)) (mul_pos hMass hDist)

/-- The source contributes no second derivative; off the vacuum sphere an isotropic term remains. -/
theorem goldstone_tilted_quartic_hessian (coupling r : ℝ) (h v u w : E) :
    fderiv ℝ (fderiv ℝ (goldstoneTiltedQuartic coupling r h)) v u w =
      4 * coupling * (‖v‖ ^ 2 - r ^ 2) * ⟪u, w⟫_ℝ +
        8 * coupling * ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ := by
  have hGrad : fderiv ℝ (goldstoneTiltedQuartic coupling r h) =
      fun x : E => (4 * coupling * (‖x‖ ^ 2 - r ^ 2)) • innerSL ℝ x - innerSL ℝ h := by
    funext x
    have hx := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (r ^ 2)).pow 2).const_mul coupling)
    have hTilt : HasFDerivAt (fun z : E => ⟪h, z⟫_ℝ) (innerSL ℝ h) x :=
      (innerSL ℝ h).hasFDerivAt
    have hPot : fderiv ℝ (goldstoneTiltedQuartic coupling r h) x =
        coupling • ((2 • (‖x‖ ^ 2 - r ^ 2) ^ (2 - 1 : ℕ)) • (2 • innerSL ℝ x)) - innerSL ℝ h :=
      (hx.sub hTilt).fderiv
    rw [hPot]
    ext z
    simp [smul_eq_mul, two_smul] <;> ring
  have hc := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.sub_const (r ^ 2)).const_mul (4 * coupling)
  have hInner : HasFDerivAt (fun x : E => innerSL ℝ x)
      (innerSL ℝ (E := E)) v := (innerSL ℝ).hasFDerivAt
  have hPot := (hc.smul hInner).sub_const (innerSL ℝ h)
  change HasFDerivAt
    (fun x : E => (4 * coupling * (‖x‖ ^ 2 - r ^ 2)) • innerSL ℝ x - innerSL ℝ h) _ v at hPot
  rw [hGrad, hPot.fderiv]
  simp [smul_eq_mul, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] <;> ring_nf <;> rfl

end Coelestis.QuantumFieldTheory
