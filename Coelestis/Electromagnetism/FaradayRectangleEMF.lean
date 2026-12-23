import Mathlib

/-!
# Faraday's law in integral form for a fixed rectangular loop

Faraday's law of induction in integral form: for a loop that does not move, the electromotive
force around the loop equals minus the time derivative of the magnetic flux through it,
`EMF(t) = -dΦ/dt`. This file proves it for a fixed axis-aligned rectangle in a plane, starting
from the differential law `∂B_z/∂t = -(∂E_y/∂x - ∂E_x/∂y)` (the normal component of
`∇ × E = -∂B/∂t`) taken as a hypothesis.

Setting (planar reduction). Points of the plane `z = 0` are `p = (x, y) : ℝ × ℝ`. The fields are
* `Ex Ey : ℝ → ℝ × ℝ → ℝ`: the in-plane components of the electric field at time `t`;
* `Bz : ℝ → ℝ × ℝ → ℝ`: the component of the magnetic field normal to the plane;
* `Bt : ℝ → ℝ × ℝ → ℝ`: its time derivative `∂B_z/∂t`.
The loop is the boundary of the closed rectangle `[a, b] × [c, d]` (`Set.Icc (a, c) (b, d)`),
with `a ≤ b` and `c ≤ d`.

Orientation. The loop is traversed counterclockwise seen from `+z` (bottom edge left to right,
right edge upwards, top edge right to left, left edge downwards) and the surface normal is `+z`,
the right-hand rule. `rectEMF` is the circulation `∮ E · dl` in this sense and `rectFlux` is
`∫∫ B_z dx dy`.

Assumptions, all explicit hypotheses.
* `hEx`, `hEy`: for every `t`, `Ex t` and `Ey t` are `C¹` on the plane.
* `hBcont`: for every `t`, `Bz t` is continuous on the plane.
* `hBt`: for every `t` and `p`, `s ↦ Bz s p` has derivative `Bt t p` at `t`.
* `hBtCont`: `(t, p) ↦ Bt t p` is jointly continuous (this gives the domination needed to
  differentiate under the integral on the compact rectangle).
* `hFaraday`: `∂_x E_y - ∂_y E_x = -Bt` at every time and point (the differential law).

Results.
* `rectEMF_eq_integral_curl` (static Stokes on a rectangle): the circulation of a `C¹` planar
  field around the rectangle equals the integral of `∂_x E_y - ∂_y E_x` over it. Reproved from
  Mathlib's divergence theorem on a rectangle `integral_divergence_prod_Icc_of_hasFDerivAt_of_le`
  applied to `(E_y, -E_x)`; the declaration `dlmf_1_6_44_rect` of mhogrefe/azurite (Apache-2.0)
  served as the template for this step, but no code was copied or imported.
* `hasDerivAt_rectFlux` (Leibniz rule): `Φ'(t) = ∫∫ ∂B_z/∂t`, by
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with a constant bound from the continuity
  of `Bt` on the compact set `[t - 1, t + 1] × [a, b] × [c, d]`.
* `faraday_rect_hasDerivAt`, `faraday_rect_emf`: `Φ` has derivative `-EMF(t)` at `t`, so
  `EMF(t) = -dΦ/dt`.

Proof sketch. Differentiate the flux under the integral, substitute `hFaraday`, pull the sign out
of the integral and apply the static rectangle lemma.

Not covered: moving or deforming loops (motional EMF and the full flux rule); non-planar,
non-rectangular or non-axis-aligned loops; fields that are not `C¹` or only distributional; the
derivation of the planar data from three-dimensional fields. In particular no corollary chains to
Physlib's `Electromagnetism.ThreeDimension.faradayLaw` (EL-05.4): that theorem is stated for
`Time`/`Space`-typed fields built from `C^∞` potentials, and restricting its `z`-component of
`∇ × E` to the plane `x₂ = 0` and matching `∂ₜ` with `HasDerivAt` needs glue that is not written
here. The planar `hFaraday` is assumed instead.

Sources to be checked: Faraday (1832); any textbook statement of the integral law for a fixed
loop.

Catalogue id: EL-78 (depending on EL-05). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Set

/-- Circulation `∮ E · dl` of the planar field `(Ex, Ey)` around the boundary of
`[a, b] × [c, d]`, counterclockwise: bottom edge `y = c` left to right, right edge `x = b`
upwards, top edge `y = d` right to left, left edge `x = a` downwards. -/
noncomputable def rectEMF (Ex Ey : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  (∫ x in a..b, Ex (x, c)) + (∫ y in c..d, Ey (b, y)) - (∫ x in a..b, Ex (x, d))
    - ∫ y in c..d, Ey (a, y)

/-- Flux `∫∫ B_z dx dy` of the normal field `Bz` through `[a, b] × [c, d]`, normal `+z`. -/
noncomputable def rectFlux (Bz : ℝ × ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  ∫ p in Icc (a, c) (b, d), Bz p

/-- Static Stokes (Green) theorem on a rectangle: the counterclockwise circulation of a `C¹`
planar field equals the integral of its curl `∂_x E_y - ∂_y E_x` over the rectangle. -/
theorem rectEMF_eq_integral_curl (Ex Ey : ℝ × ℝ → ℝ) (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (hEx : ContDiff ℝ 1 Ex) (hEy : ContDiff ℝ 1 Ey) :
    rectEMF Ex Ey a b c d =
      ∫ p in Icc (a, c) (b, d), (fderiv ℝ Ey p (1, 0) - fderiv ℝ Ex p (0, 1)) := by
  have hdEx : ∀ p, HasFDerivAt Ex (fderiv ℝ Ex p) p := fun p =>
    (hEx.differentiable one_ne_zero p).hasFDerivAt
  have hdEy : ∀ p, HasFDerivAt Ey (fderiv ℝ Ey p) p := fun p =>
    (hEy.differentiable one_ne_zero p).hasFDerivAt
  have hcont : Continuous fun p : ℝ × ℝ =>
      fderiv ℝ Ey p (1, 0) + (-fderiv ℝ Ex p) (0, 1) :=
    ((hEy.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hEx.continuous_fderiv one_ne_zero).neg.clm_apply continuous_const)
  have hGreen : (∫ p in Icc (a, c) (b, d), fderiv ℝ Ey p (1, 0) + (-fderiv ℝ Ex p) (0, 1)) =
      (((∫ x in a..b, -Ex (x, d)) - ∫ x in a..b, -Ex (x, c)) + ∫ y in c..d, Ey (b, y))
        - ∫ y in c..d, Ey (a, y) :=
    integral_divergence_prod_Icc_of_hasFDerivAt_of_le Ey (fun p => -Ex p)
      (fderiv ℝ Ey) (fun p => -fderiv ℝ Ex p) (a, c) (b, d) ⟨hab, hcd⟩
      hEy.continuous.continuousOn hEx.continuous.neg.continuousOn
      (fun p _ => hdEy p) (fun p _ => (hdEx p).neg)
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  have hcongr : (fun p : ℝ × ℝ => fderiv ℝ Ey p (1, 0) - fderiv ℝ Ex p (0, 1)) =
      fun p => fderiv ℝ Ey p (1, 0) + (-fderiv ℝ Ex p) (0, 1) := by
    funext p
    rw [ContinuousLinearMap.neg_apply, sub_eq_add_neg]
  rw [rectEMF, hcongr, hGreen, intervalIntegral.integral_neg, intervalIntegral.integral_neg]
  ring

/-- Leibniz rule for the flux through the fixed rectangle: if `∂B_z/∂t = Bt` pointwise and `Bt`
is jointly continuous, then `dΦ/dt = ∫∫ ∂B_z/∂t`. -/
theorem hasDerivAt_rectFlux (Bz Bt : ℝ → ℝ × ℝ → ℝ) (a b c d t : ℝ)
    (hBcont : ∀ s, Continuous (Bz s))
    (hBt : ∀ s p, HasDerivAt (fun r => Bz r p) (Bt s p) s)
    (hBtCont : Continuous fun q : ℝ × (ℝ × ℝ) => Bt q.1 q.2) :
    HasDerivAt (fun s => rectFlux (Bz s) a b c d) (∫ p in Icc (a, c) (b, d), Bt t p) t := by
  have hK : IsCompact (Metric.closedBall t 1 ×ˢ Icc (a, c) (b, d)) :=
    (isCompact_closedBall t 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hBtCont.continuousOn
  have hBtt : Continuous (Bt t) :=
    hBtCont.comp (continuous_const.prodMk continuous_id)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc (a, c) (b, d))) (F := Bz) (F' := Bt) (x₀ := t)
    (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s => (hBcont s).aestronglyMeasurable)
    ((hBcont t).continuousOn.integrableOn_compact isCompact_Icc)
    hBtt.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun p hp s hs =>
      hC (s, p) (mk_mem_prod hs hp))
    (continuousOn_const.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun p s _ => hBt s p)
  exact key.2

/-- **Faraday's law, integral form, for a fixed rectangle.** Under the differential law
`∂_x E_y - ∂_y E_x = -∂B_z/∂t`, the flux `Φ(t)` through `[a, b] × [c, d]` (normal `+z`) has
derivative `-EMF(t)`, the EMF taken counterclockwise. -/
theorem faraday_rect_hasDerivAt (Ex Ey Bz Bt : ℝ → ℝ × ℝ → ℝ) (a b c d t : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hEx : ∀ s, ContDiff ℝ 1 (Ex s)) (hEy : ∀ s, ContDiff ℝ 1 (Ey s))
    (hBcont : ∀ s, Continuous (Bz s))
    (hBt : ∀ s p, HasDerivAt (fun r => Bz r p) (Bt s p) s)
    (hBtCont : Continuous fun q : ℝ × (ℝ × ℝ) => Bt q.1 q.2)
    (hFaraday : ∀ s p, fderiv ℝ (Ey s) p (1, 0) - fderiv ℝ (Ex s) p (0, 1) = -Bt s p) :
    HasDerivAt (fun s => rectFlux (Bz s) a b c d) (-rectEMF (Ex t) (Ey t) a b c d) t := by
  have hflux := hasDerivAt_rectFlux Bz Bt a b c d t hBcont hBt hBtCont
  have hint : (∫ p in Icc (a, c) (b, d), Bt t p) = -rectEMF (Ex t) (Ey t) a b c d := by
    rw [rectEMF_eq_integral_curl (Ex t) (Ey t) a b c d hab hcd (hEx t) (hEy t),
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hFaraday, neg_neg]
  rw [hint] at hflux
  exact hflux

/-- **Faraday's law, integral form**: `EMF(t) = -dΦ/dt` for the fixed rectangle. -/
theorem faraday_rect_emf (Ex Ey Bz Bt : ℝ → ℝ × ℝ → ℝ) (a b c d t : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hEx : ∀ s, ContDiff ℝ 1 (Ex s)) (hEy : ∀ s, ContDiff ℝ 1 (Ey s))
    (hBcont : ∀ s, Continuous (Bz s))
    (hBt : ∀ s p, HasDerivAt (fun r => Bz r p) (Bt s p) s)
    (hBtCont : Continuous fun q : ℝ × (ℝ × ℝ) => Bt q.1 q.2)
    (hFaraday : ∀ s p, fderiv ℝ (Ey s) p (1, 0) - fderiv ℝ (Ex s) p (0, 1) = -Bt s p) :
    rectEMF (Ex t) (Ey t) a b c d = -deriv (fun s => rectFlux (Bz s) a b c d) t := by
  rw [(faraday_rect_hasDerivAt Ex Ey Bz Bt a b c d t hab hcd hEx hEy hBcont hBt hBtCont
    hFaraday).deriv, neg_neg]

end Coelestis.Electromagnetism
