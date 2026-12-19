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
