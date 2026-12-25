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

/-!
## EA-23.2 · Rice's J-integral is equal on two contours between flat traction-free faces

**Theory.** Rice (1968): in a homogeneous hyperelastic body without body forces, the
J-integral `J = ∫_Γ (W dy − σᵢⱼ nⱼ ∂ₓuᵢ ds) = ∫_Γ (P₀ dy − P₁ dx)`, with Rice current
`Pⱼ = W δ₀ⱼ − σᵢⱼ ∂₀uᵢ`, has the same value on any two contours that start on one flat
traction-free face parallel to the crack (the `x` axis) and end on the other. This module joins
the two existing halves of that argument: local conservation `div P = 0` derived from the
elastic field equations (EA-38, `rice_current_field_divergence_zero`) and the strip
(divergence-theorem) step with vanishing face terms (EA-23.1, `rice_open_crack_strip`).

**Setting.** A displacement field `u : Fin 2 → ℝ² → ℝ`, a strain-energy density `W` of the
displacement gradient with Piola stress law `S` (`dW = Σ Sᵢⱼ dHᵢⱼ`), and a `C²` strip
`Φ : ℝ × ℝ → ℝ²`; the two contours are `s ↦ Φ(0, s)` and `s ↦ Φ(1, s)` for `s ∈ [0, 1]`, and the
edges `t ↦ Φ(t, 0)`, `t ↦ Φ(t, 1)` run along the faces. The J-integral of contour `t` is
`∫₀¹ (P₀ (∂ₛΦ)₂ − P₁ (∂ₛΦ)₁) ds` evaluated at `Φ(t, s)`.

**Assumptions** (explicit hypotheses, required at every point `Φ z` of the strip image):
`u` is `C²` near the point (smooth up to the faces), `W` is Fréchet differentiable at `∇u`
with stress `S(∇u)`, the stress field is differentiable, equilibrium `Σⱼ ∂ⱼσᵢⱼ = 0` holds
(no body forces), and `W`, `S` do not depend on position (homogeneous material). On the
edges `s = 0, 1` the strip is tangent to the `x` direction and the face is traction-free,
`σᵢ₁ = 0`.

**Version.** Flat notch faces: because the field is single valued and differentiable in a
neighbourhood of each face point, the two faces must be distinct lines (a notch with flat
faces, which Rice's paper includes); a sharp crack whose two faces coincide geometrically,
with different traces on the two sides, is not covered. Contours must be joined by a global
`C²` strip.

**Not covered.** General rectifiable contours, sharp cracks with two-sided traces, the
energy-release interpretation `J = G = K²/E'` (EA-15), plasticity, dynamics and three
dimensions.

Catalogue id EA-23.2. Written by Claude Opus 5.5 medium (2026-12-25) and appended to this GPT-6.2 Sol module.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory

/-- A linear functional on the plane in coordinates. -/
private theorem clm_apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ) :
    L w = w.1 * L (1, 0) + w.2 * L (0, 1) := by
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem displacementGradient_differentiableAt (u : Fin 2 → ℝ × ℝ → ℝ) {y : ℝ × ℝ}
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (u i) y) :
    DifferentiableAt ℝ (displacementGradient u) y := by
  have hG : ∀ i, DifferentiableAt ℝ (fderiv ℝ (u i)) y := fun i =>
    ((hSmooth i).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [differentiableAt_pi]
  intro i
  rw [differentiableAt_pi]
  intro j
  exact (hG i).clm_apply (differentiableAt_const _)

private theorem riceCurrentField_differentiableAt (u : Fin 2 → ℝ × ℝ → ℝ)
    (W : (Fin 2 → Fin 2 → ℝ) → ℝ) (S : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    {y : ℝ × ℝ} (dW : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ)
    (hSmooth : ∀ i, ContDiffAt ℝ 2 (u i) y)
    (hEnergy : HasFDerivAt W dW (displacementGradient u y))
    (hStressDiff : ∀ i j, DifferentiableAt ℝ (fun y => S (displacementGradient u y) i j) y)
    (j : Fin 2) : DifferentiableAt ℝ (riceCurrentField W S u j) y := by
  have hH := displacementGradient_differentiableAt u hSmooth
  have hW : DifferentiableAt ℝ (fun y => W (displacementGradient u y)) y :=
    hEnergy.differentiableAt.comp y hH
  have hcomp : ∀ i, DifferentiableAt ℝ (fun y => displacementGradient u y i 0) y := fun i =>
    differentiableAt_pi.mp (differentiableAt_pi.mp hH i) 0
  show DifferentiableAt ℝ (fun y => (if j = 0 then W (displacementGradient u y) else 0) -
    ∑ i, S (displacementGradient u y) i j * displacementGradient u y i 0) y
  have h1 : DifferentiableAt ℝ (fun y => if j = 0 then W (displacementGradient u y) else 0) y := by
    by_cases hj : j = 0
    · simpa [hj] using hW
    · simp [hj]
  have h2 : DifferentiableAt ℝ
      (fun y => ∑ i, S (displacementGradient u y) i j * displacementGradient u y i 0) y :=
    DifferentiableAt.fun_sum fun i _ => (hStressDiff i j).fun_mul (hcomp i)
  exact h1.sub h2

theorem rice_elastic_notch_strip
    (u : Fin 2 → ℝ × ℝ → ℝ) (W : (Fin 2 → Fin 2 → ℝ) → ℝ)
    (S : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (dW : ℝ × ℝ → (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (hStrip : ContDiff ℝ 2 Φ)
    (hSmooth : ∀ z i, ContDiffAt ℝ 2 (u i) (Φ z))
    (hEnergy : ∀ z, HasFDerivAt W (dW z) (displacementGradient u (Φ z)))
    (hStress : ∀ z K, dW z K = ∑ i, ∑ j, S (displacementGradient u (Φ z)) i j * K i j)
    (hStressDiff : ∀ z i j,
      DifferentiableAt ℝ (fun y => S (displacementGradient u y) i j) (Φ z))
    (hEquil : ∀ z i,
      ∑ j, fderiv ℝ (fun y => S (displacementGradient u y) i j) (Φ z) (planeBasis j) = 0)
    (hFace : ∀ t s : ℝ, s = 0 ∨ s = 1 →
      (fderiv ℝ Φ (t, s) (1, 0)).2 = 0 ∧
        ∀ i, S (displacementGradient u (Φ (t, s))) i 1 = 0) :
    (∫ s in (0 : ℝ)..1,
      riceCurrentField W S u 0 (Φ (0, s)) * (fderiv ℝ Φ (0, s) (0, 1)).2 -
        riceCurrentField W S u 1 (Φ (0, s)) * (fderiv ℝ Φ (0, s) (0, 1)).1) =
      ∫ s in (0 : ℝ)..1,
        riceCurrentField W S u 0 (Φ (1, s)) * (fderiv ℝ Φ (1, s) (0, 1)).2 -
          riceCurrentField W S u 1 (Φ (1, s)) * (fderiv ℝ Φ (1, s) (0, 1)).1 := by
  have hΦ : ∀ z, HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z =>
    ((hStrip.differentiable (by simp)) z).hasFDerivAt
  have hΦ2 : ∀ z, DifferentiableAt ℝ (fderiv ℝ Φ) z := fun z =>
    (hStrip.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTangent : ∀ (v : ℝ × ℝ) z, HasFDerivAt (fun w => fderiv ℝ Φ w v)
      ((fderiv ℝ (fderiv ℝ Φ) z).flip v) z := by
    intro v z
    have h := (hΦ2 z).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  have hCurrent : ∀ (j : Fin 2) z, HasFDerivAt (fun w => riceCurrentField W S u j (Φ w))
      ((fderiv ℝ (riceCurrentField W S u j) (Φ z)).comp (fderiv ℝ Φ z)) z := fun j z =>
    ((riceCurrentField_differentiableAt u W S (dW z) (hSmooth z) (hEnergy z)
      (hStressDiff z) j).hasFDerivAt).comp z (hΦ z)
  have hmix : ∀ z, (fderiv ℝ (fderiv ℝ Φ) z).flip (0, 1) (1, 0) =
      (fderiv ℝ (fderiv ℝ Φ) z).flip (1, 0) (0, 1) := by
    intro z
    simp only [ContinuousLinearMap.flip_apply]
    exact (hStrip.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have hjet : ∀ z, ∃ a b c : ℝ,
      (fderiv ℝ (riceCurrentField W S u 0) (Φ z)).comp (fderiv ℝ Φ z) (1, 0) =
          a * (fderiv ℝ Φ z (1, 0)).1 + b * (fderiv ℝ Φ z (1, 0)).2 ∧
      (fderiv ℝ (riceCurrentField W S u 0) (Φ z)).comp (fderiv ℝ Φ z) (0, 1) =
          a * (fderiv ℝ Φ z (0, 1)).1 + b * (fderiv ℝ Φ z (0, 1)).2 ∧
      (fderiv ℝ (riceCurrentField W S u 1) (Φ z)).comp (fderiv ℝ Φ z) (1, 0) =
          c * (fderiv ℝ Φ z (1, 0)).1 - a * (fderiv ℝ Φ z (1, 0)).2 ∧
      (fderiv ℝ (riceCurrentField W S u 1) (Φ z)).comp (fderiv ℝ Φ z) (0, 1) =
          c * (fderiv ℝ Φ z (0, 1)).1 - a * (fderiv ℝ Φ z (0, 1)).2 := by
    intro z
    have hdiv := rice_current_field_divergence_zero u W S (Φ z) (dW z) (hSmooth z)
      (hEnergy z) (hStress z) (hStressDiff z) (hEquil z)
    rw [Fin.sum_univ_two] at hdiv
    change fderiv ℝ (riceCurrentField W S u 0) (Φ z) (1, 0) +
      fderiv ℝ (riceCurrentField W S u 1) (Φ z) (0, 1) = 0 at hdiv
    refine ⟨fderiv ℝ (riceCurrentField W S u 0) (Φ z) (1, 0),
      fderiv ℝ (riceCurrentField W S u 0) (Φ z) (0, 1),
      fderiv ℝ (riceCurrentField W S u 1) (Φ z) (1, 0), ?_, ?_, ?_, ?_⟩
    · rw [ContinuousLinearMap.comp_apply, clm_apply_pair (fderiv ℝ (riceCurrentField W S u 0) (Φ z))]
      ring
    · rw [ContinuousLinearMap.comp_apply, clm_apply_pair (fderiv ℝ (riceCurrentField W S u 0) (Φ z))]
      ring
    · rw [ContinuousLinearMap.comp_apply, clm_apply_pair (fderiv ℝ (riceCurrentField W S u 1) (Φ z))]
      linear_combination (fderiv ℝ Φ z (1, 0)).2 * hdiv
    · rw [ContinuousLinearMap.comp_apply, clm_apply_pair (fderiv ℝ (riceCurrentField W S u 1) (Φ z))]
      linear_combination (fderiv ℝ Φ z (0, 1)).2 * hdiv
  have hface : ∀ t s : ℝ, s = 0 ∨ s = 1 →
      (fderiv ℝ Φ (t, s) (1, 0)).2 = 0 ∧ ∃ (W' : ℝ) (σ : Fin 2 → Fin 2 → ℝ) (u' : Fin 2 → ℝ),
        riceCurrentField W S u 1 (Φ (t, s)) = riceCurrent W' σ u' 1 ∧ ∀ i, σ i 1 = 0 := by
    intro t s hs
    obtain ⟨hTan, hTraction⟩ := hFace t s hs
    exact ⟨hTan, W (displacementGradient u (Φ (t, s))), S (displacementGradient u (Φ (t, s))),
      fun i => displacementGradient u (Φ (t, s)) i 0, rfl, hTraction⟩
  exact rice_open_crack_strip
    (fun z => riceCurrentField W S u 0 (Φ z)) (fun z => riceCurrentField W S u 1 (Φ z))
    (fun z => fderiv ℝ Φ z (1, 0)) (fun z => fderiv ℝ Φ z (0, 1))
    (fun z => (fderiv ℝ (riceCurrentField W S u 0) (Φ z)).comp (fderiv ℝ Φ z))
    (fun z => (fderiv ℝ (riceCurrentField W S u 1) (Φ z)).comp (fderiv ℝ Φ z))
    (fun z => (fderiv ℝ (fderiv ℝ Φ) z).flip (1, 0))
    (fun z => (fderiv ℝ (fderiv ℝ Φ) z).flip (0, 1))
    (hCurrent 0) (hCurrent 1) (hTangent (1, 0)) (hTangent (0, 1)) hmix hjet hface

end Coelestis.Elasticity
