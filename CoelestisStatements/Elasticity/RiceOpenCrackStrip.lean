import Mathlib
import CoelestisStatements.Elasticity.RiceConfigurationalCurrent

/-!
# EA-23 · J-integral along open contours between opposite crack faces

Parameterize the annular region cut along a straight crack by a strip.
U and V are the t and s tangents, respectively. P and Q are the two
configurational-current components in strip coordinates, with independent
traces at s=0 and s=1. The derivative data express the Cartesian chain
rule for a divergence-free current (EA-38). Face tractions and tangency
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
  sorry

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

/-- **Rice's J-integral for a homogeneous elastic body with flat traction-free faces.** Two
contours from one face to the other, joined by a `C²` strip along the faces, carry the same
J-integral, with `div P = 0` derived from the elastic field equations. -/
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
  sorry

end Coelestis.Elasticity
