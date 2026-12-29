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

-- ==== appended: R-FL09-EA23-EA63 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## EA-23.3 · Rice's J-integral around a sharp crack with one-sided traces

**Theory.** Rice (1968): in a homogeneous hyperelastic body without body forces, the J-integral
`J = ∫_Γ (P₀ dy − P₁ dx)` of the Rice current `Pⱼ = W δ₀ⱼ − σᵢⱼ ∂₀uᵢ` has the same value on any
two contours that run around a crack tip from one traction-free crack face to the other. Here the
crack is sharp: its two faces may lie on the same line, and the displacement gradient has
different one-sided traces on them, so the field is regular only on the cut domain.

**Setting.** The region between the two contours is parametrized by a `C²` strip
`Φ : [0, 1]² → ℝ²`; the contours are `s ↦ Φ(0, s)` and `s ↦ Φ(1, s)` and the edges `s = 0`, `s = 1`
run along the lower and upper crack faces. The displacement `u : Fin 2 → ℝ² → ℝ` is used only at
the points `Φ(t, s)` with `0 < s < 1`, off the crack line; `Φ` need not be injective, and the
images of the two face edges may coincide.

**Assumptions** (explicit hypotheses).
* Field equations at every strip point with `0 < t, s < 1`: `u` is `C²` near `Φ z`, `W` is
  Fréchet differentiable at `∇u` with stress `S(∇u)` (`dW = Σ Sᵢⱼ dHᵢⱼ`), the stress field is
  differentiable and in equilibrium `Σⱼ ∂ⱼσᵢⱼ = 0`; `W` and `S` are continuous and do not depend on
  position (homogeneous material).
* One-sided traces: a function `H` on the closed square, continuous there, equals `∇u ∘ Φ` at
  every point with `0 < s < 1` (contours included). Its values on `s = 0` and `s = 1` are the
  traces of the displacement gradient on the lower and upper faces, taken from the side the strip
  lies on; they need not agree with each other or with any value of `u` on the crack line.
* On both face edges the strip is tangent to the `x` axis and the traced stress is traction-free,
  `Sᵢ₁(H) = 0`.

**Proof.** The pulled-back Rice flux, written with `H`, is continuous on the closed square and
differentiable inside it with zero divergence (EA-38.3, chain rule and symmetric second
derivatives of `Φ`). The divergence theorem on the square with continuity up to the boundary
(Mathlib `integral2_divergence_prod_of_hasFDerivAt_off_countable`) leaves the two contour fluxes
and the face fluxes, which vanish by tangency and zero traction. The contour integrands equal the
traced ones except at the endpoints `s = 0, 1`, a null set.

**Not covered.** General rectifiable contours, the energy-release interpretation `J = G = K²/E'`
(EA-15), plasticity, dynamics and three dimensions.

Catalogue id EA-23.3. Written by Claude Opus 5.5 medium (2026-12-25) and appended to this
GPT-6.2 Sol module.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Set MeasureTheory

/-- **Rice's J-integral for a sharp crack** (EA-23.3). Two contours from one traction-free face
of a (possibly sharp) crack to the other, joined by a `C²` strip, carry the same J-integral when
the displacement is a `C²` elastic equilibrium field off the faces whose gradient has continuous
one-sided traces `H` on the faces. -/
theorem rice_sharp_crack_strip
    (u : Fin 2 → ℝ × ℝ → ℝ) (W : (Fin 2 → Fin 2 → ℝ) → ℝ)
    (S : (Fin 2 → Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (dW : ℝ × ℝ → (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ) (Φ : ℝ × ℝ → ℝ × ℝ)
    (H : ℝ × ℝ → Fin 2 → Fin 2 → ℝ)
    (hStrip : ContDiff ℝ 2 Φ) (hW : Continuous W) (hS : Continuous S)
    (hSmooth : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∀ i, ContDiffAt ℝ 2 (u i) (Φ z))
    (hEnergy : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      HasFDerivAt W (dW z) (displacementGradient u (Φ z)))
    (hStress : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      ∀ K, dW z K = ∑ i, ∑ j, S (displacementGradient u (Φ z)) i j * K i j)
    (hStressDiff : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∀ i j,
      DifferentiableAt ℝ (fun y => S (displacementGradient u y) i j) (Φ z))
    (hEquil : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∀ i,
      ∑ j, fderiv ℝ (fun y => S (displacementGradient u y) i j) (Φ z) (planeBasis j) = 0)
    (hTrace : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hTraceEq : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, H z = displacementGradient u (Φ z))
    (hFace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, s = 0 ∨ s = 1 →
      (fderiv ℝ Φ (t, s) (1, 0)).2 = 0 ∧ ∀ i, S (H (t, s)) i 1 = 0) :
    (∫ s in (0 : ℝ)..1,
      riceCurrentField W S u 0 (Φ (0, s)) * (fderiv ℝ Φ (0, s) (0, 1)).2 -
        riceCurrentField W S u 1 (Φ (0, s)) * (fderiv ℝ Φ (0, s) (0, 1)).1) =
      ∫ s in (0 : ℝ)..1,
        riceCurrentField W S u 0 (Φ (1, s)) * (fderiv ℝ Φ (1, s) (0, 1)).2 -
          riceCurrentField W S u 1 (Φ (1, s)) * (fderiv ℝ Φ (1, s) (0, 1)).1 := by
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 with hOdef
  set Sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hSqdef
  have hOopen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hOsub : O ⊆ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := prod_mono Ioo_subset_Icc_self subset_rfl
  -- smoothness of the strip
  have hΦ : ∀ z, HasFDerivAt Φ (fderiv ℝ Φ z) z := fun z =>
    ((hStrip.differentiable (by simp)) z).hasFDerivAt
  have hΦ1 : Continuous (fderiv ℝ Φ) := hStrip.continuous_fderiv (by simp)
  have hΦ2 : ∀ z, DifferentiableAt ℝ (fderiv ℝ Φ) z := fun z =>
    (hStrip.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTangent : ∀ (v : ℝ × ℝ) z, HasFDerivAt (fun w => fderiv ℝ Φ w v)
      ((fderiv ℝ (fderiv ℝ Φ) z).flip v) z := by
    intro v z
    have h := (hΦ2 z).hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h
  have hsym : ∀ z, fderiv ℝ (fderiv ℝ Φ) z (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ Φ) z (0, 1) (1, 0) := fun z =>
    (hStrip.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have hCurrent : ∀ (j : Fin 2), ∀ z ∈ O, HasFDerivAt (fun w => riceCurrentField W S u j (Φ w))
      ((fderiv ℝ (riceCurrentField W S u j) (Φ z)).comp (fderiv ℝ Φ z)) z := fun j z hz =>
    ((riceCurrentField_differentiableAt u W S (dW z) (hSmooth z hz) (hEnergy z hz)
      (hStressDiff z hz) j).hasFDerivAt).comp z (hΦ z)
  -- traced currents and fluxes
  set Pb : ℝ × ℝ → ℝ := fun z => riceCurrent (W (H z)) (S (H z)) (fun i => H z i 0) 0 with hPb
  set Qb : ℝ × ℝ → ℝ := fun z => riceCurrent (W (H z)) (S (H z)) (fun i => H z i 0) 1 with hQb
  have hPbeq : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, Pb w = riceCurrentField W S u 0 (Φ w) := by
    intro w hw
    simp only [hPb, riceCurrentField, hTraceEq w hw]
  have hQbeq : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, Qb w = riceCurrentField W S u 1 (Φ w) := by
    intro w hw
    simp only [hQb, riceCurrentField, hTraceEq w hw]
  set F : ℝ × ℝ → ℝ := fun z =>
    Pb z * (fderiv ℝ Φ z (0, 1)).2 - Qb z * (fderiv ℝ Φ z (0, 1)).1 with hF
  set G : ℝ × ℝ → ℝ := fun z =>
    -(Pb z * (fderiv ℝ Φ z (1, 0)).2 - Qb z * (fderiv ℝ Φ z (1, 0)).1) with hG
  -- continuity up to the boundary
  have hHij : ∀ i j, ContinuousOn (fun z => H z i j) Sq := fun i j =>
    (continuous_apply_apply i j).comp_continuousOn hTrace
  have hSij : ∀ i j, ContinuousOn (fun z => S (H z) i j) Sq := fun i j =>
    ((continuous_apply_apply i j).comp hS).comp_continuousOn hTrace
  have hPbc : ContinuousOn Pb Sq := by
    have e : Pb = fun z => W (H z) - ∑ i, S (H z) i 0 * H z i 0 := by
      funext z; simp [hPb, riceCurrent]
    rw [e]
    exact (hW.comp_continuousOn hTrace).sub
      (continuousOn_finsetSum _ fun i _ => (hSij i 0).mul (hHij i 0))
  have hQbc : ContinuousOn Qb Sq := by
    have e : Qb = fun z => -∑ i, S (H z) i 1 * H z i 0 := by
      funext z; simp [hQb, riceCurrent]
    rw [e]
    exact (continuousOn_finsetSum _ fun i _ => (hSij i 1).mul (hHij i 0)).neg
  have hTc : ∀ v : ℝ × ℝ, Continuous fun z => fderiv ℝ Φ z v := fun v =>
    hΦ1.clm_apply continuous_const
  have hFc : ContinuousOn F Sq :=
    (hPbc.mul (hTc (0, 1)).snd.continuousOn).sub (hQbc.mul (hTc (0, 1)).fst.continuousOn)
  have hGc : ContinuousOn G Sq :=
    ((hPbc.mul (hTc (1, 0)).snd.continuousOn).sub (hQbc.mul (hTc (1, 0)).fst.continuousOn)).neg
  -- derivatives inside the square
  set dP := fun z => (fderiv ℝ (riceCurrentField W S u 0) (Φ z)).comp (fderiv ℝ Φ z) with hdP
  set dQ := fun z => (fderiv ℝ (riceCurrentField W S u 1) (Φ z)).comp (fderiv ℝ Φ z) with hdQ
  set D := fun (v : ℝ × ℝ) z =>
    (riceCurrentField W S u 0 (Φ z) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((fderiv ℝ (fderiv ℝ Φ) z).flip v)) +
      (fderiv ℝ Φ z v).2 • dP z) -
    (riceCurrentField W S u 1 (Φ z) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((fderiv ℝ (fderiv ℝ Φ) z).flip v)) +
      (fderiv ℝ Φ z v).1 • dQ z) with hD
  have hDflux : ∀ (v : ℝ × ℝ), ∀ z ∈ O, HasFDerivAt (fun w =>
      riceCurrentField W S u 0 (Φ w) * (fderiv ℝ Φ w v).2 -
        riceCurrentField W S u 1 (Φ w) * (fderiv ℝ Φ w v).1) (D v z) z := fun v z hz =>
    ((hCurrent 0 z hz).mul (hTangent v z).snd).sub ((hCurrent 1 z hz).mul (hTangent v z).fst)
  have hFd : ∀ z ∈ O, HasFDerivAt F (D (0, 1) z) z := by
    intro z hz
    refine (hDflux (0, 1) z hz).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hOopen.mem_nhds hz) fun w hw => ?_)
    simp only [hF, hPbeq w (hOsub hw), hQbeq w (hOsub hw)]
  have hGd : ∀ z ∈ O, HasFDerivAt G (-D (1, 0) z) z := by
    intro z hz
    refine (hDflux (1, 0) z hz).neg.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hOopen.mem_nhds hz) fun w hw => ?_)
    simp only [hG, hPbeq w (hOsub hw), hQbeq w (hOsub hw), Pi.neg_apply]
  -- zero divergence inside the square
  have hclosed : ∀ z ∈ O, D (0, 1) z (1, 0) + (-D (1, 0) z) (0, 1) = 0 := by
    intro z hz
    have hdiv := rice_current_field_divergence_zero u W S (Φ z) (dW z) (hSmooth z hz)
      (hEnergy z hz) (hStress z hz) (hStressDiff z hz) (hEquil z hz)
    rw [Fin.sum_univ_two] at hdiv
    change fderiv ℝ (riceCurrentField W S u 0) (Φ z) (1, 0) +
      fderiv ℝ (riceCurrentField W S u 1) (Φ z) (0, 1) = 0 at hdiv
    have e0 := clm_apply_pair (fderiv ℝ (riceCurrentField W S u 0) (Φ z))
    have e1 := clm_apply_pair (fderiv ℝ (riceCurrentField W S u 1) (Φ z))
    simp only [hD, hdP, hdQ, neg_apply, sub_apply,
      add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
    rw [e0 (fderiv ℝ Φ z (1, 0)), e0 (fderiv ℝ Φ z (0, 1)), e1 (fderiv ℝ Φ z (1, 0)),
      e1 (fderiv ℝ Φ z (0, 1)), hsym z]
    linear_combination ((fderiv ℝ Φ z (1, 0)).1 * (fderiv ℝ Φ z (0, 1)).2 -
      (fderiv ℝ Φ z (1, 0)).2 * (fderiv ℝ Φ z (0, 1)).1) * hdiv
  -- divergence theorem on the closed square
  set f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := O.indicator (fun z => D (0, 1) z) with hf'
  set g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := O.indicator (fun z => -D (1, 0) z) with hg'
  have hzero : ∀ z, f' z (1, 0) + g' z (0, 1) = 0 := by
    intro z
    by_cases hz : z ∈ O
    · simp only [hf', hg', Set.indicator_of_mem hz]
      exact hclosed z hz
    · simp [hf', hg', hz]
  have hsq : uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1 = Sq := by
    simp only [uIcc_of_le zero_le_one, hSqdef]
  have hint : IntegrableOn (fun x => f' x (1, 0) + g' x (0, 1))
      (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) := by
    simp only [hzero]
    exact integrableOn_zero
  have hdivthm := integral2_divergence_prod_of_hasFDerivAt_off_countable F G f' g' 0 0 1 1 ∅
    countable_empty (by rw [hsq]; exact hFc) (by rw [hsq]; exact hGc)
    (fun z hz => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one, sdiff_empty] at hz
      have hz' : z ∈ O := hz
      rw [hf', Set.indicator_of_mem hz']
      exact hFd z hz')
    (fun z hz => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one, sdiff_empty] at hz
      have hz' : z ∈ O := hz
      rw [hg', Set.indicator_of_mem hz']
      exact hGd z hz')
    hint
  -- the face fluxes vanish
  have hGface : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, s = 0 ∨ s = 1 → G (t, s) = 0 := by
    intro t ht s hs
    obtain ⟨hTan, hTr⟩ := hFace t ht s hs
    have hQ0 : Qb (t, s) = 0 := rice_current_crack_face_zero _ _ hTr
    simp only [hG, hTan, hQ0, mul_zero, zero_mul, sub_zero, neg_zero]
  have hface : ∀ s : ℝ, s = 0 ∨ s = 1 → ∫ x in (0 : ℝ)..1, G (x, s) = 0 := by
    intro s hs
    have h : ∫ x in (0 : ℝ)..1, G (x, s) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le zero_le_one] at hx
        exact hGface x hx s hs
    rw [h]
    simp
  simp only [hzero, intervalIntegral.integral_zero, hface 1 (Or.inr rfl),
    hface 0 (Or.inl rfl), sub_zero, zero_add] at hdivthm
  -- contour integrands agree with the traced ones off the endpoints
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 1 := by
    rw [ae_iff]
    simp
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, (∫ y in (0 : ℝ)..1, F (t, y)) =
      ∫ y in (0 : ℝ)..1, riceCurrentField W S u 0 (Φ (t, y)) * (fderiv ℝ Φ (t, y) (0, 1)).2 -
        riceCurrentField W S u 1 (Φ (t, y)) * (fderiv ℝ Φ (t, y) (0, 1)).1 := by
    intro t ht
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have hts : (t, s) ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := ⟨ht, hmem.1, lt_of_le_of_ne hmem.2 hs⟩
    simp only [hF, hPbeq _ hts, hQbeq _ hts]
  rw [← hconv 0 ⟨le_rfl, zero_le_one⟩, ← hconv 1 ⟨zero_le_one, le_rfl⟩]
  linarith

end Coelestis.Elasticity
