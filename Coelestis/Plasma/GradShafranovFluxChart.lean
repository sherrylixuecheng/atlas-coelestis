import Mathlib

/-!
# PL-64 · Local chart of a regular axisymmetric flux curve (part of PL-11)

In the meridional plane, if the smooth poloidal flux has nonzero
partial derivative along the second coordinate, its level set near
the base point is a graph over the first coordinate. The coordinates
may be ordered with either the radius or height as the graph variable.
For a positive-radius base point this graph stays at positive radius
after shrinking the neighborhood. The implicit function theorem is
used locally, so critical points and relations between disconnected
components are outside the result.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Filter
open scoped Topology ContDiff

/-- The regular level curve through the base point has a differentiable local graph. -/
theorem gradShafranov_local_flux_chart (ψ radius : ℝ × ℝ → ℝ) (u : ℝ × ℝ)
    (hψ : ContDiffAt ℝ 1 ψ u) (hRadius : 0 < radius u)
    (hRadCont : ContinuousAt radius u)
    (hTransverse : fderiv ℝ ψ u (0, 1) ≠ 0) :
    ∃ g : ℝ → ℝ, g u.1 = u.2 ∧ ContDiffAt ℝ 1 g u.1 ∧
      (∀ᶠ x in 𝓝 u.1, 0 < radius (x, g x) ∧ ψ (x, g x) = ψ u) ∧
      (∀ᶠ v in 𝓝 u, ψ v = ψ u ↔ g v.1 = v.2) := by
  let d := fderiv ℝ ψ u (0, 1)
  let A : ℝ →L[ℝ] ℝ := fderiv ℝ ψ u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ d hTransverse).toContinuousLinearEquiv
  have hA : A.IsInvertible := by
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change d * x = fderiv ℝ ψ u (0, x)
    rw [show ((0 : ℝ), x) = x • ((0 : ℝ), (1 : ℝ)) by simp,
      ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  have hn : (1 : ℕ∞ω) ≠ 0 := by decide
  let g := hψ.implicitFunction hn hA
  have hg0 : g u.1 = u.2 := hψ.implicitFunction_apply_self hn hA
  have hg : ContDiffAt ℝ 1 g u.1 := hψ.contDiffAt_implicitFunction hn hA
  refine ⟨g, hg0, hg, ?_, hψ.eventually_apply_eq_iff_implicitFunction hn hA⟩
  have hGraph : ContinuousAt (fun x => (x, g x)) u.1 :=
    continuousAt_id.prodMk hg.continuousAt
  have hAt : ContinuousAt radius (u.1, g u.1) := by rw [hg0]; exact hRadCont
  have hRadGraph : ContinuousAt (fun x => radius (x, g x)) u.1 :=
    ContinuousAt.comp' (f := fun x => (x, g x)) (g := radius) hAt hGraph
  have hPos : ∀ᶠ x in 𝓝 u.1, 0 < radius (x, g x) :=
    continuousAt_const.eventually_lt hRadGraph (by simpa only [hg0] using hRadius)
  exact hPos.and (hψ.eventually_apply_implicitFunction hn hA)

end Coelestis.Plasma
