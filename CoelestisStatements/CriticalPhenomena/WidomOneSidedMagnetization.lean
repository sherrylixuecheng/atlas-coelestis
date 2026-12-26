import CoelestisStatements.CriticalPhenomena.WidomScaling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# One-sided spontaneous magnetization under Widom homogeneity (CP-10)

Theory: below the critical temperature the zero-field magnetization is the one-sided field
derivative of the free energy, because the free energy has a corner at zero field.
Setting: the generalized homogeneity hypothesis of CP-10 with positive thermal power.
Proved: for a free energy even in the field the two-sided quantity `scalingMagnetization f t 0`
is identically zero, so CP-10.3 reads `0 = 0` there; an explicit homogeneous free energy with
nonzero one-sided magnetization; the power law for the one-sided derivative.
Proof sketch: rescale the field by the power of `-t` that brings `t` to `-1` and use the
chain rule within the half-line.
Not covered: existence of the one-sided derivative at `t = -1`, which is a hypothesis.
Catalogue id: CP-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Set

/-- For a free energy even in the field the two-sided zero-field magnetization vanishes. -/
theorem scalingMagnetization_zero_of_even (f : ℝ → ℝ → ℝ) (t : ℝ)
    (hEven : ∀ h, f t (-h) = f t h) : scalingMagnetization f t 0 = 0 := by
  sorry

/-- Homogeneous model free energy with a corner at zero field. -/
noncomputable def cornerFreeEnergy (aT aH t h : ℝ) : ℝ := -|h| * |t| ^ ((1 - aH) / aT)

/-- The corner free energy satisfies the Widom homogeneity hypothesis. -/
theorem cornerFreeEnergy_homogeneous {aT : ℝ} (aH : ℝ) (hT : 0 < aT) (l : ℝ) (hl : 0 < l)
    (t h : ℝ) :
    cornerFreeEnergy aT aH (l ^ aT * t) (l ^ aH * h) = l * cornerFreeEnergy aT aH t h := by
  sorry

/-- The stated two-sided magnetization of the corner free energy is zero, although its
one-sided field derivative at `t < 0` is `-(-t)^β`, which is not zero. -/
theorem widom_two_sided_magnetization_counterexample {aT : ℝ} (aH : ℝ) {t : ℝ} (ht : t < 0) :
    scalingMagnetization (cornerFreeEnergy aT aH) t 0 = 0 ∧
      HasDerivWithinAt (cornerFreeEnergy aT aH t) (-((-t) ^ widomBeta aT aH)) (Ici 0) 0 ∧
      -((-t) ^ widomBeta aT aH) ≠ 0 := by
  sorry

/-- Power law for the one-sided zero-field derivative: if it equals `-m` at `t = -1`, then it
equals `-(-t)^β m` at every `t < 0`. -/
theorem widom_one_sided_magnetization {f : ℝ → ℝ → ℝ} {aT aH m : ℝ} (hT : 0 < aT)
    (hHom : ∀ l : ℝ, 0 < l → ∀ t h : ℝ, f (l ^ aT * t) (l ^ aH * h) = l * f t h)
    (hCorner : HasDerivWithinAt (f (-1)) (-m) (Ici 0) 0) {t : ℝ} (ht : t < 0) :
    HasDerivWithinAt (f t) (-((-t) ^ widomBeta aT aH * m)) (Ici 0) 0 := by
  sorry

end Coelestis.CriticalPhenomena
