import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# SR-11 · Thomas–Wigner rotation from two perpendicular boosts (statement)

**Theory.** Two Lorentz boosts along different directions do not compose to a boost. Their product
is a pure boost followed by a spatial rotation, the Thomas–Wigner rotation (Thomas 1926). For a
boost with speed `v₁` along `x` followed by a boost with speed `v₂` along `y`,
`B(v₂ ŷ) B(v₁ x̂) = R(θ) B(w)`, where `B(w)` is the pure (rotation-free) boost with velocity
`w = (v₁, v₂ / γ₁)`, whose Lorentz factor is `γ₁ γ₂`, and `R(θ)` rotates the `(x, y)` plane through

  `cos θ = (γ₁ + γ₂) / (1 + γ₁ γ₂)`,  `sin θ = γ₁ γ₂ v₁ v₂ / (1 + γ₁ γ₂)`,

with `γᵢ = 1 / √(1 - vᵢ²)`. The rotation is trivial exactly when `v₁ v₂ = 0`, that is, when at
least one of the two perpendicular boosts is the identity. The boost velocity and rotation matrix
are unique; the real angle `θ` is therefore determined modulo `2π`.

**Setting.** Finite-dimensional, 1+2 space-time (the two boost directions span the plane in
which the rotation acts; the third spatial axis is a spectator and is left out). Explicit `3 × 3`
real matrices in coordinates `(t, x, y)`, units with `c = 1`. Boosts use the passive sign
convention of Physlib and SR-02 (`x' = γ (x - v t)`); a product `M₂ M₁` means "apply `M₁` first".
With this convention and order, the unique representative of `θ` in `(-π/2, π/2)` has the sign of
`v₁ v₂` (and `cos θ > 0`); the opposite order of the two boosts is not stated here.

**Assumptions** (explicit hypotheses, not built into the definitions): speeds below light,
`|v₁| < 1`, `|v₂| < 1`, and `wx² + wy² < 1` for the velocity of a general pure boost.

**Not covered here.** The infinitesimal Thomas precession rate of an accelerated frame and its
role in atomic spin–orbit coupling; the opposite order of the boosts; boosts in non-perpendicular
directions and in 3+1 dimensions (the result for perpendicular boosts embeds there by acting
trivially on `z`); the group structure of the Lorentz group (SR-01) and collinear velocity
addition (SR-02).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SpecialRelativity/ThomasWigner.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id SR-11
(propositions SR-11.1 … SR-11.3).
-/

namespace Coelestis.SpecialRelativity

open Matrix

/-- Lorentz factor of the plane velocity `(wx, wy)` (units `c = 1`):
`γ = 1 / √(1 - (wx² + wy²))`. -/
noncomputable def planeGamma (wx wy : ℝ) : ℝ := 1 / Real.sqrt (1 - (wx ^ 2 + wy ^ 2))

/-- Boost with velocity `v` along `x` in 1+2 dimensions, coordinates `(t, x, y)`, with the
passive sign convention `t' = γ (t - v x)`, `x' = γ (x - v t)`, `y' = y`. -/
noncomputable def planeBoostX (v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeGamma v 0, -planeGamma v 0 * v, 0;
     -planeGamma v 0 * v, planeGamma v 0, 0;
     0, 0, 1]

/-- Boost with velocity `v` along `y` in 1+2 dimensions, coordinates `(t, x, y)`:
`t' = γ (t - v y)`, `x' = x`, `y' = γ (y - v t)`. -/
noncomputable def planeBoostY (v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeGamma 0 v, 0, -planeGamma 0 v * v;
     0, 1, 0;
     -planeGamma 0 v * v, 0, planeGamma 0 v]

/-- Pure boost (rotation-free, symmetric) with plane velocity `w = (wx, wy)` and
`γ = planeGamma wx wy`: time row and column `(γ, -γ w)`, spatial block
`δᵢⱼ + γ² wᵢ wⱼ / (1 + γ)`. Since
`γ² w² = γ² - 1`, this is the usual `δᵢⱼ + (γ - 1) wᵢ wⱼ / w²`, written without dividing by `w²`. -/
noncomputable def planeBoost (wx wy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeGamma wx wy, -planeGamma wx wy * wx, -planeGamma wx wy * wy;
     -planeGamma wx wy * wx, 1 + planeGamma wx wy ^ 2 * wx ^ 2 / (1 + planeGamma wx wy),
       planeGamma wx wy ^ 2 * wx * wy / (1 + planeGamma wx wy);
     -planeGamma wx wy * wy, planeGamma wx wy ^ 2 * wx * wy / (1 + planeGamma wx wy),
       1 + planeGamma wx wy ^ 2 * wy ^ 2 / (1 + planeGamma wx wy)]

/-- Spatial rotation by the angle `θ` in the `(x, y)` plane, acting trivially on `t`. -/
noncomputable def planeRotation (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, Real.cos θ, -Real.sin θ;
     0, Real.sin θ, Real.cos θ]

/-- The Minkowski metric `diag(1, -1, -1)` in 1+2 dimensions. -/
def minkowski3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]

/-- **SR-11 · The pure boost is a Lorentz transformation.** For `|w| < 1`,
`B(w)ᵀ η B(w) = η`. -/
theorem planeBoost_isLorentz {wx wy : ℝ} (hw : wx ^ 2 + wy ^ 2 < 1) :
    (planeBoost wx wy)ᵀ * minkowski3 * planeBoost wx wy = minkowski3 := by
  sorry

/-- **SR-11 · Axis boosts are pure boosts.** For `|v| < 1`, the pure boost with velocity `v x̂` is
`planeBoostX v` and the one with velocity `v ŷ` is `planeBoostY v`. -/
theorem planeBoost_axes {v : ℝ} (hv : |v| < 1) :
    planeBoost v 0 = planeBoostX v ∧ planeBoost 0 v = planeBoostY v := by
  sorry

/-- **SR-11 · Composite velocity.** For `|v₁|, |v₂| < 1`, the velocity `w = (v₁, v₂ / γ₁)` of the
pure-boost factor is below light speed, and its Lorentz factor is `γ₁ γ₂`. -/
theorem thomasWigner_composite_velocity {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    v₁ ^ 2 + (v₂ / planeGamma v₁ 0) ^ 2 < 1 ∧
      planeGamma v₁ (v₂ / planeGamma v₁ 0) = planeGamma v₁ 0 * planeGamma 0 v₂ := by
  sorry

/-- **SR-11.1 · Thomas–Wigner decomposition of two perpendicular boosts.** For `|v₁|, |v₂| < 1`,
the boost `v₁` along `x` followed by the boost `v₂` along `y` is a pure boost with velocity
`(v₁, v₂ / γ₁)` followed by a spatial rotation through `θ`, where
`cos θ = (γ₁ + γ₂) / (1 + γ₁ γ₂)` and `sin θ = γ₁ γ₂ v₁ v₂ / (1 + γ₁ γ₂)`. -/
theorem thomasWigner_decomposition {v₁ v₂ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1) :
    ∃ θ : ℝ,
      Real.cos θ = (planeGamma v₁ 0 + planeGamma 0 v₂) / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) ∧
      Real.sin θ =
        planeGamma v₁ 0 * planeGamma 0 v₂ * v₁ * v₂ / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) ∧
      planeBoostY v₂ * planeBoostX v₁ = planeRotation θ * planeBoost v₁ (v₂ / planeGamma v₁ 0) := by
  sorry

/-- **SR-11.2 · Uniqueness of the decomposition.** If the same product of perpendicular boosts is
written as `R(θ) B(w)` with any angle `θ` and any velocity `|w| < 1`, then `w = (v₁, v₂ / γ₁)` and
`θ` has the cosine and sine of SR-11.1, so the rotation is unique and the angle is determined
modulo `2π`. -/
theorem thomasWigner_unique {v₁ v₂ wx wy θ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1)
    (hw : wx ^ 2 + wy ^ 2 < 1)
    (hdecomp : planeBoostY v₂ * planeBoostX v₁ = planeRotation θ * planeBoost wx wy) :
    wx = v₁ ∧ wy = v₂ / planeGamma v₁ 0 ∧
      Real.cos θ = (planeGamma v₁ 0 + planeGamma 0 v₂) / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) ∧
      Real.sin θ =
        planeGamma v₁ 0 * planeGamma 0 v₂ * v₁ * v₂ / (1 + planeGamma v₁ 0 * planeGamma 0 v₂) := by
  sorry

/-- **SR-11.3 · No rotation exactly for collinear boosts.** In any such decomposition the
Thomas–Wigner rotation is the identity if and only if `v₁ v₂ = 0`. -/
theorem thomasWigner_rotation_eq_one_iff {v₁ v₂ wx wy θ : ℝ} (hv₁ : |v₁| < 1) (hv₂ : |v₂| < 1)
    (hw : wx ^ 2 + wy ^ 2 < 1)
    (hdecomp : planeBoostY v₂ * planeBoostX v₁ = planeRotation θ * planeBoost wx wy) :
    planeRotation θ = 1 ↔ v₁ * v₂ = 0 := by
  sorry

end Coelestis.SpecialRelativity
