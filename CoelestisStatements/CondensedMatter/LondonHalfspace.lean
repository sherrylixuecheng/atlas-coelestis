import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Physlib.SpaceAndTime.Space.Derivatives.Curl

/-!
# London penetration into a superconducting half-space (CD-18)

Assume the planar, static London equation B'' = B / λ² on x ≥ 0, with
λ > 0 and the field tending to zero in the bulk. The two integrating
factors give the growing and decaying modes. Bulk decay eliminates
the growing mode and the surface value fixes the other coefficient.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Filter Set
open scoped Topology

/-- The half-space field is uniquely determined by its surface value and bulk decay. -/
theorem london_halfspace_decay (B D : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hB : ∀ x ≥ 0, HasDerivAt B (D x) x)
    (hD : ∀ x ≥ 0, HasDerivAt D (B x / lam ^ 2) x)
    (hbulk : Tendsto B atTop (𝓝 0)) :
    ∀ x ≥ 0, B x = B 0 * Real.exp (-x / lam) := by
  sorry

/-! ### CD-18 restore (appended 2026-12-25, Claude Opus 5.5 medium): from the 3D London equation

Physlib's `Space` (three-dimensional Euclidean space) with its coordinate derivatives,
`Space.curl` and `Space.div`. The planar field `B(p) = f(p₀) ẑ` is divergence free, its curl is
`−f'(x) ŷ` and its double curl is `−f''(x) ẑ`. Hence the London equation
`∇ × ∇ × B = −B/λ²` in the open superconducting half-space `x > 0` is the planar ODE
`f'' = f/λ²`. With `f` of class `C²` on `x > 0`, continuous up to the surface `x = 0` and decaying
into the bulk, `london_halfspace_decay` (applied on `[ε, ∞)` and `ε → 0⁺`) gives
`f(x) = f(0) e^{−x/λ}`. The field outside the superconductor is not constrained. The microscopic
expression for `λ` is outside this result.
-/

/-- The planar London field `B(p) = f(p₀) ẑ` on three-dimensional space. -/
noncomputable def londonPlanarField (f : ℝ → ℝ) (p : Space) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, f (p 0)]

/-- `∇ · (f(x) ẑ) = 0`. -/
theorem london_planar_div (f : ℝ → ℝ) (p : Space) (hf : DifferentiableAt ℝ f (p 0)) :
    Space.div (londonPlanarField f) p = 0 := by
  sorry

/-- `∇ × (f(x) ẑ) = −f'(x) ŷ`. -/
theorem london_planar_curl (f : ℝ → ℝ) (p : Space) (hf : DifferentiableAt ℝ f (p 0)) :
    Space.curl (londonPlanarField f) p = WithLp.toLp 2 ![0, -deriv f (p 0), 0] := by
  sorry

/-- `∇ × ∇ × (f(x) ẑ) = −f''(x) ẑ` when `f` is differentiable near `x` and `f'` at `x`. -/
theorem london_planar_curl_curl (f : ℝ → ℝ) (p : Space)
    (hf : ∀ᶠ y in 𝓝 (p 0), DifferentiableAt ℝ f y)
    (hf' : DifferentiableAt ℝ (deriv f) (p 0)) :
    Space.curl (Space.curl (londonPlanarField f)) p =
      WithLp.toLp 2 ![0, 0, -deriv (deriv f) (p 0)] := by
  sorry

/-- CD-18 from the three-dimensional London equation: if the planar field `B = f(x) ẑ`
satisfies `∇ × ∇ × B = −B/λ²` in the open half-space `x > 0`, with `f` of class `C²` there,
continuous up to the surface and tending to zero in the bulk, then `B` is divergence free there
and `f(x) = f(0) e^{−x/λ}` for every `x ≥ 0`. -/
theorem london_halfspace_decay_of_curl_curl (f : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hf : ContDiffOn ℝ 2 f (Set.Ioi 0))
    (hcont : ContinuousWithinAt f (Set.Ici 0) 0)
    (hLondon : ∀ p : Space, 0 < p 0 →
      Space.curl (Space.curl (londonPlanarField f)) p =
        -(1 / lam ^ 2) • londonPlanarField f p)
    (hbulk : Tendsto f atTop (𝓝 0)) :
    (∀ p : Space, 0 < p 0 → Space.div (londonPlanarField f) p = 0) ∧
      ∀ x ≥ 0, f x = f 0 * Real.exp (-x / lam) := by
  sorry

end Coelestis.CondensedMatter
