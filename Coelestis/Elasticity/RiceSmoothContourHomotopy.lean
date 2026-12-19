import Mathlib

/-!
# EA-23 · Path independence through a smooth contour homotopy

Represent two closed curves by the ends of a differentiable periodic
parametrized strip. Pull back the two-dimensional normal-flux form
P dY − Q dX. The chain and product rules show that its curl is the
physical current divergence times the Jacobian of the strip, with
the mixed strip derivatives cancelling. If the current is
divergence-free throughout the strip, integration on the parameter
rectangle shows equality of the two contour fluxes. A strip crossing
a traction-free crack requires separate crack-face terms.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open MeasureTheory Set

/-- Parametrized outward normal-flux density for a planar current. -/
def riceNormalFluxDensity (P Q : ℝ × ℝ → ℝ) (x tangent : ℝ × ℝ) : ℝ :=
  P x * tangent.2 - Q x * tangent.1

/-- Divergence-free current flux is invariant along a smooth strip of closed contours. -/
theorem rice_smooth_contour_homotopy_flux
    (P Q : ℝ × ℝ → ℝ) (Γ Γt Γs : ℝ × ℝ → ℝ × ℝ)
    (dP dQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (dΓ dΓt dΓs : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hP : ∀ x, HasFDerivAt P (dP x) x) (hQ : ∀ x, HasFDerivAt Q (dQ x) x)
    (hΓ : ∀ z, HasFDerivAt Γ (dΓ z) z)
    (hΓt : ∀ z, HasFDerivAt Γt (dΓt z) z)
    (hΓs : ∀ z, HasFDerivAt Γs (dΓs z) z)
    (ht : ∀ z, dΓ z (1, 0) = Γt z) (hs : ∀ z, dΓ z (0, 1) = Γs z)
    (hMixed : ∀ z, dΓs z (1, 0) = dΓt z (0, 1))
    (hDiv : ∀ z, dP (Γ z) (1, 0) + dQ (Γ z) (0, 1) = 0)
    (hPeriod : ∀ t : ℝ, Γ (t, 0) = Γ (t, 1) ∧ Γt (t, 0) = Γt (t, 1)) :
    (∫ s in (0 : ℝ)..1, riceNormalFluxDensity P Q (Γ (0, s)) (Γs (0, s))) =
      ∫ s in (0 : ℝ)..1, riceNormalFluxDensity P Q (Γ (1, s)) (Γs (1, s)) := by
  let F := fun z => riceNormalFluxDensity P Q (Γ z) (Γs z)
  let G := fun z => -riceNormalFluxDensity P Q (Γ z) (Γt z)
  have hFD (z : ℝ × ℝ) :=
    (((hP (Γ z)).comp z (hΓ z)).mul (hΓs z).snd).sub
      (((hQ (Γ z)).comp z (hΓ z)).mul (hΓs z).fst)
  have hGD (z : ℝ × ℝ) :=
    ((((hP (Γ z)).comp z (hΓ z)).mul (hΓt z).snd).sub
      (((hQ (Γ z)).comp z (hΓ z)).mul (hΓt z).fst)).neg
  have hF : Differentiable ℝ F := fun z => (hFD z).differentiableAt
  have hG : Differentiable ℝ G := fun z => (hGD z).differentiableAt
  have hLin (A : ℝ × ℝ →L[ℝ] ℝ) (p : ℝ × ℝ) :
      A p = p.1 * A (1, 0) + p.2 * A (0, 1) := by
    conv_lhs => rw [show p = p.1 • ((1 : ℝ), (0 : ℝ)) +
        p.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
    rfl
  have hPullback (z : ℝ × ℝ) :
      fderiv ℝ F z (1, 0) + fderiv ℝ G z (0, 1) = 0 := by
    have hFDeriv := (hFD z).fderiv
    have hGDeriv := (hGD z).fderiv
    change fderiv ℝ F z = _ at hFDeriv
    change fderiv ℝ G z = _ at hGDeriv
    rw [hFDeriv, hGDeriv]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ht, hs, hMixed]
    rw [hLin (dP (Γ z)) (Γt z), hLin (dP (Γ z)) (Γs z),
      hLin (dQ (Γ z)) (Γt z), hLin (dQ (Γ z)) (Γs z)]
    linear_combination ((Γt z).1 * (Γs z).2 - (Γt z).2 * (Γs z).1) * hDiv z
  have hI : IntegrableOn (fun z => fderiv ℝ F z (1, 0) + fderiv ℝ G z (0, 1))
      (Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) := by simp only [hPullback]; exact integrableOn_zero
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G
    (fderiv ℝ F) (fderiv ℝ G) (0, 0) (1, 1) ⟨by norm_num, by norm_num⟩
    hF.continuous.continuousOn hG.continuous.continuousOn
    (fun z _ => (hF z).hasFDerivAt) (fun z _ => (hG z).hasFDerivAt) hI
  have hClosed (t : ℝ) : G (t, 0) = G (t, 1) := by
    unfold G
    rw [(hPeriod t).1, (hPeriod t).2]
  have he : (∫ s in (0 : ℝ)..1, F (1, s)) -
      (∫ s in (0 : ℝ)..1, F (0, s)) = 0 := by
    simpa only [hPullback, integral_zero, hClosed, sub_self, zero_add] using h.symm
  exact (sub_eq_zero.mp he).symm

end Coelestis.Elasticity
