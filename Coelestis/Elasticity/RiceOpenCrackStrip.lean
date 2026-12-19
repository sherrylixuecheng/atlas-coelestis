import Mathlib
import Coelestis.Elasticity.RiceConfigurationalCurrent

/-!
# EA-23 · J-integral along open contours between opposite crack faces

Parameterize the annular region cut along a straight crack by a strip.
U and V are the t and s tangents, respectively. P and Q are the two
configurational-current components in strip coordinates, with independent
traces at s=0 and s=1. The derivative data express the Cartesian chain
rule for a divergence-free current (EA-38). The proof differentiates the
normal flux in its current and tangent arguments, cancels the mixed
tangent terms, and integrates the remaining identity in strip coordinates.
Face tractions and tangency
kill the end terms separately. No periodic identification or equality
of the two face displacements is imposed. A smooth strip is required.
-/

set_option autoImplicit false
open Set Filter Topology
open MeasureTheory
namespace Coelestis.Elasticity

/-- For two contours joined by a smooth strip, the straight traction-free
edges contribute zero even when their tangential current traces differ. -/
theorem rice_open_crack_strip
    (P Q : ℝ × ℝ → ℝ) (U V : ℝ × ℝ → ℝ × ℝ)
    (dP dQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (dU dV : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
    (hp : ∀ z, HasFDerivAt P (dP z) z) (hq : ∀ z, HasFDerivAt Q (dQ z) z)
    (hu : ∀ z, HasFDerivAt U (dU z) z) (hv : ∀ z, HasFDerivAt V (dV z) z)
    (hmix : ∀ z, dV z (1, 0) = dU z (0, 1))
    (hjet : ∀ z, ∃ a b c : ℝ,
      dP z (1, 0) = a * (U z).1 + b * (U z).2 ∧
      dP z (0, 1) = a * (V z).1 + b * (V z).2 ∧
      dQ z (1, 0) = c * (U z).1 - a * (U z).2 ∧
      dQ z (0, 1) = c * (V z).1 - a * (V z).2)
    (hface : ∀ t s : ℝ, s = 0 ∨ s = 1 →
      (U (t,s)).2 = 0 ∧ ∃ (W : ℝ) (σ : Fin 2 → Fin 2 → ℝ) (u : Fin 2 → ℝ),
        Q (t,s) = riceCurrent W σ u 1 ∧ ∀ i, σ i 1 = 0) :
    (∫ s in (0 : ℝ)..1, P (0,s) * (V (0,s)).2 - Q (0,s) * (V (0,s)).1) =
      ∫ s in (0 : ℝ)..1, P (1,s) * (V (1,s)).2 - Q (1,s) * (V (1,s)).1 := by
  let flux := fun (p q : ℝ) (w : ℝ × ℝ) => p * w.2 - q * w.1
  let F := fun z => flux (P z) (Q z) (V z)
  let G := fun z => -flux (P z) (Q z) (U z)
  let D := fun (X : ℝ × ℝ → ℝ × ℝ)
      (dX : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ) z =>
    (P z • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (dX z)) + (X z).2 • dP z) -
    (Q z • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (dX z)) + (X z).1 • dQ z)
  have hD (X : ℝ × ℝ → ℝ × ℝ) (dX : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (hX : ∀ z, HasFDerivAt X (dX z) z) (z) :
      HasFDerivAt (fun w => flux (P w) (Q w) (X w)) (D X dX z) z := by
    exact ((hp z).mul (hX z).snd).sub ((hq z).mul (hX z).fst)
  have hApply (X : ℝ × ℝ → ℝ × ℝ) (dX : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (z w : ℝ × ℝ) :
      D X dX z w = flux (dP z w) (dQ z w) (X z) + flux (P z) (Q z) (dX z w) := by
    simp only [D, flux, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    ring
  have hclosed (z : ℝ × ℝ) : D V dV z (1, 0) + (-D U dU z) (0, 1) = 0 := by
    rw [neg_apply, hApply, hApply, hmix]
    obtain ⟨a, b, c, hPt, hPs, hQt, hQs⟩ := hjet z
    have hcurrent :
        flux (dP z (1, 0)) (dQ z (1, 0)) (V z) =
          flux (dP z (0, 1)) (dQ z (0, 1)) (U z) := by
      simp only [flux, hPt, hPs, hQt, hQs]
      ring
    rw [hcurrent, add_neg_cancel]
  have hside (t s : ℝ) (hs : s = 0 ∨ s = 1) : G (t, s) = 0 := by
    obtain ⟨hparallel, W, σ, u, hQ, htraction⟩ := hface t s hs
    have hnormal : Q (t, s) = 0 :=
      hQ.trans (rice_current_crack_face_zero W u htraction)
    simp [G, flux, hparallel, hnormal]
  have hDF (z) : HasFDerivAt F (D V dV z) z := hD V dV hv z
  have hDG (z) : HasFDerivAt G (-D U dU z) z := (hD U dU hu z).neg
  have hI : IntegrableOn (fun z => D V dV z (1, 0) + (-D U dU z) (0, 1))
      (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1) := by
    simp only [hclosed]
    exact integrableOn_zero
  have hboundary := integral2_divergence_prod_of_hasFDerivAt_off_countable
    F G (D V dV) (fun z => -D U dU z) 0 0 1 1 ∅ countable_empty
    (continuous_iff_continuousAt.mpr (fun z => (hDF z).continuousAt)).continuousOn
    (continuous_iff_continuousAt.mpr (fun z => (hDG z).continuousAt)).continuousOn
    (fun z _ => hDF z) (fun z _ => hDG z) hI
  have hface0 : ∀ t, G (t, 0) = 0 := fun t => hside t 0 (.inl rfl)
  have hface1 : ∀ t, G (t, 1) = 0 := fun t => hside t 1 (.inr rfl)
  simp only [hclosed, hface0, hface1, intervalIntegral.integral_zero,
    sub_zero, zero_add] at hboundary
  exact sub_eq_zero.mp hboundary.symm |>.symm

end Coelestis.Elasticity
