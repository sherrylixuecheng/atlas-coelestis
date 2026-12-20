import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import CoelestisStatements.SpecialRelativity.ThomasWigner

/-!
# SR-11 extension · Thomas–Wigner rotation for two boosts at an arbitrary angle (statement)

**Theory.** A boost with speed `v₁` along `x` followed by a boost with speed `v₂` along the unit
vector `n = (cos φ, sin φ)` is again a pure boost followed by a spatial rotation (the
Thomas–Wigner rotation). With `γ₁ = γ(v₁)`, `γ₂ = γ(v₂)` and `p = v₁ v₂ cos φ` (the dot product of
the two velocities),

  `B(v₂ n) B(v₁ x̂) = R(θ) B(w)`,
  `w = ((v₁ + v₂ cos φ) / (1 + p), v₂ sin φ / (γ₁ (1 + p)))`,  `γ_w = γ₁ γ₂ (1 + p)`,
  `θ = 2 arctan (γ₁ γ₂ v₁ v₂ sin φ / (1 + γ_w + γ₁ + γ₂))`,

so that `tan (θ / 2) = γ₁ γ₂ v₁ v₂ sin φ / (1 + γ_w + γ₁ + γ₂)`, and, with
`D = (1 + γ_w)(1 + γ₁)(1 + γ₂)`,
`cos θ = (1 + γ_w + γ₁ + γ₂)² / D - 1` and `sin θ = γ₁ γ₂ v₁ v₂ sin φ (1 + γ_w + γ₁ + γ₂) / D`.
The angle is given as an explicit real number, the representative in `(-π, π)`. Its sign is that
of `v₁ v₂ sin φ`. For `φ = π / 2` these reduce to the perpendicular formulas of SR-11
(`cos θ = (γ₁ + γ₂)/(1 + γ₁γ₂)`, `sin θ = γ₁γ₂v₁v₂/(1 + γ₁γ₂)`); for `φ = 0` the rotation is
trivial and `w` is the collinear velocity sum of SR-02.

**Setting.** 1+2 dimensions, `c = 1`, explicit `3 × 3` matrices in `(t, x, y)` with Physlib's
passive sign convention, reusing SR-11's `planeGamma`, `planeBoostX`, `planeBoost` and
`planeRotation`. A product `M₂ M₁` applies `M₁` first. Because a rotation of the plane carries
every configuration of two boosts to one with the first boost along `x`, fixing the first boost
on the `x` axis loses no generality up to conjugation by a rotation (that conjugation is not
stated here).

**Assumptions** (explicit hypotheses): `|v₁| < 1`, `|v₂| < 1`; `φ` is any real angle.

This file is a statement only: the proofs are `sorry`; they live in
`Coelestis/SpecialRelativity/ThomasWignerOblique.lean` under the same names.

**Proof sketch.** `1 - |w|² = (1 - v₁²)(1 - v₂²)/(1 + p)²`, which gives `|w| < 1` and
`γ_w = γ₁γ₂(1 + p)`. The double-angle formulas give
`cos θ (K² + N²) = K² - N²` and `sin θ (K² + N²) = 2 N K` for `θ = 2 arctan (N / K)`, and
`K² + N² = 2 D` for `K = 1 + γ_w + γ₁ + γ₂`, `N = γ₁γ₂v₁v₂ sin φ` (using `γᵢ²(1 - vᵢ²) = 1` and
`cos² φ + sin² φ = 1`). The nine matrix entries are then polynomial identities modulo these
relations; each is closed by `linear_combination` with a certificate computed offline and
checked symbolically.

**Not covered.** The opposite order of the two boosts; uniqueness of the decomposition for
oblique boosts (proved only for perpendicular boosts in SR-11); conjugation by a rotation to
put the first boost on another axis; 3+1 dimensions; Thomas precession of an accelerated frame
and its small-velocity limit.

Catalogue id: SR-11 extension (proposed; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix

/-- **SR-11 extension · Composite velocity of two oblique boosts.** For `|v₁|, |v₂| < 1` and any
angle `φ`, the velocity `w = ((v₁ + v₂ cos φ)/(1 + v₁v₂ cos φ), v₂ sin φ/(γ₁(1 + v₁v₂ cos φ)))` is
below light speed and its Lorentz factor is `γ₁ γ₂ (1 + v₁ v₂ cos φ)`. -/
theorem thomasWigner_oblique_velocity {v₁ v₂ φ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    ((v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ)) ^ 2 +
        (v₂ * Real.sin φ / (planeGamma v₁ 0 * (1 + v₁ * v₂ * Real.cos φ))) ^ 2 < 1 ∧
      planeGamma ((v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ))
          (v₂ * Real.sin φ / (planeGamma v₁ 0 * (1 + v₁ * v₂ * Real.cos φ))) =
        planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) := by
  sorry

/-- **SR-11 extension · Thomas–Wigner angle of two oblique boosts.** With `γ_w = γ₁γ₂(1 + p)`,
`p = v₁ v₂ cos φ`, `K = 1 + γ_w + γ₁ + γ₂`, `D = (1 + γ_w)(1 + γ₁)(1 + γ₂)` and
`θ = 2 arctan (γ₁γ₂v₁v₂ sin φ / K)`: `cos θ = K² / D - 1` and `sin θ = γ₁γ₂v₁v₂ sin φ · K / D`. -/
theorem thomasWigner_oblique_angle {v₁ v₂ φ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    Real.cos (2 * Real.arctan (planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ /
        (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
          planeGamma v₁ 0 + planeGamma v₂ 0))) =
      (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
          planeGamma v₁ 0 + planeGamma v₂ 0) ^ 2 /
        ((1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ)) *
          (1 + planeGamma v₁ 0) * (1 + planeGamma v₂ 0)) - 1 ∧
    Real.sin (2 * Real.arctan (planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ /
        (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
          planeGamma v₁ 0 + planeGamma v₂ 0))) =
      planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ *
          (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
            planeGamma v₁ 0 + planeGamma v₂ 0) /
        ((1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ)) *
          (1 + planeGamma v₁ 0) * (1 + planeGamma v₂ 0)) := by
  sorry

/-- **SR-11 extension · Thomas–Wigner decomposition of two oblique boosts.** For `|v₁|, |v₂| < 1`
and any angle `φ`, the boost `v₁` along `x` followed by the boost `v₂` along `(cos φ, sin φ)` is
the pure boost with velocity `w = ((v₁ + v₂ cos φ)/(1 + p), v₂ sin φ/(γ₁(1 + p)))`,
`p = v₁ v₂ cos φ`, followed by the rotation through
`θ = 2 arctan (γ₁γ₂v₁v₂ sin φ / (1 + γ₁γ₂(1 + p) + γ₁ + γ₂))`. -/
theorem thomasWigner_oblique_decomposition {v₁ v₂ φ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    planeBoost (v₂ * Real.cos φ) (v₂ * Real.sin φ) * planeBoostX v₁ =
      planeRotation (2 * Real.arctan (planeGamma v₁ 0 * planeGamma v₂ 0 * v₁ * v₂ * Real.sin φ /
          (1 + planeGamma v₁ 0 * planeGamma v₂ 0 * (1 + v₁ * v₂ * Real.cos φ) +
            planeGamma v₁ 0 + planeGamma v₂ 0))) *
        planeBoost ((v₁ + v₂ * Real.cos φ) / (1 + v₁ * v₂ * Real.cos φ))
          (v₂ * Real.sin φ / (planeGamma v₁ 0 * (1 + v₁ * v₂ * Real.cos φ))) := by
  sorry

end Coelestis.SpecialRelativity
