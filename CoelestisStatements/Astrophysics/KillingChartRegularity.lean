import Mathlib.Analysis.Calculus.Deriv.Slope

import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# The C¹ hypothesis of the Killing-orbit chart cannot be dropped (AC-36)

AC-36.1 obtains a local chart on the translation section only if the section map is C¹ at the base
point. The worldline `c(t) = t + 2 t² sin (1/t)`, `c(0) = 0`, along the time axis of flat space is
differentiable everywhere with `c'(0) = 1`, and `c' = -1` at the points `1/(2πk)`. It is injective
on no neighbourhood of `0`. Every section map with `F(t, x₀) = γ(c t)` near `t = 0` therefore fails
to be a local homeomorphism there; in AC-36.1 the conclusion `F(t, 0) = c t` has this form.

Setting: one real variable, then an arbitrary topological target. The flat Killing data are given
in the accompanying note, not here.
Proof sketch: a continuous injective function on an interval is strictly monotone, which is
incompatible with derivatives `1` and `-1` in the interval.
Catalogue id: AC-36. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set Filter Topology

namespace Coelestis.Astrophysics

/-- Differentiable clock with derivative one at zero that is not monotone near zero. -/
noncomputable def oscillatingClock (t : ℝ) : ℝ := t + 2 * t ^ 2 * Real.sin t⁻¹

/-- The clock has unit derivative at zero. -/
theorem oscillatingClock_hasDerivAt_zero : HasDerivAt oscillatingClock 1 0 := by
  sorry

/-- The derivative of the clock away from zero. -/
theorem oscillatingClock_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillatingClock (1 + 4 * t * Real.sin t⁻¹ - 2 * Real.cos t⁻¹) t := by
  sorry

/-- The clock runs backwards at the points `1/(2πk)`. -/
theorem oscillatingClock_deriv_neg {k : ℕ} (hk : 0 < k) :
    HasDerivAt oscillatingClock (-1) ((k : ℝ) * (2 * Real.pi))⁻¹ := by
  sorry

/-- The clock is differentiable everywhere. -/
theorem oscillatingClock_differentiable : Differentiable ℝ oscillatingClock := by
  sorry

/-- The clock is injective on no neighbourhood of zero. -/
theorem oscillatingClock_not_injOn {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ)) :
    ¬ InjOn oscillatingClock s := by
  sorry

/-- No section map that follows the clock along the time axis is a local homeomorphism at the
base point. -/
theorem no_local_chart_along_oscillatingClock {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : ℝ × X → Y} {γ : ℝ → Y} {x₀ : X}
    (hAxis : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, x₀) = γ (oscillatingClock t))
    (e : OpenPartialHomeomorph (ℝ × X) Y) (hSource : (0, x₀) ∈ e.source) :
    (e : ℝ × X → Y) ≠ F := by
  sorry

end Coelestis.Astrophysics
