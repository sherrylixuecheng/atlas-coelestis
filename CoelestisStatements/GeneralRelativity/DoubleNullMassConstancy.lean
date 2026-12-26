import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Tactic

/-!
# Constancy of the mass in a double-null spherical vacuum chart (GR-10)

The registered Birkhoff statements use diagonal areal charts, where `r` is a coordinate and
`dr` is not null. In the metric `-2 F du dv + r(u,v)² dΩ²` no such restriction is needed. The
vacuum equations used are `r_uu = (F_u/F) r_u`, `r_vv = (F_v/F) r_v` and
`r r_uv + r_u r_v = -F/2`. They make the mass function `m = (r/2)(1 + 2 r_u r_v / F)` constant on
a coordinate rectangle, including at points where `r_u` or `r_v` vanishes (horizons).

Setting: the three equations are hypotheses; their derivation from the Ricci tensor and the
Killing field `(r_v ∂_u - r_u ∂_v)/F` are not formalized here.
Proof sketch: the `u`-derivative of `m` is `r_u/2 + r_u (r_u r_v + r r_uv)/F = 0`.
Catalogue id: GR-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set

namespace Coelestis.GeneralRelativity

/-- The mass function of a spherical metric in double-null coordinates. -/
noncomputable def doubleNullMass (r ru rv F : ℝ) : ℝ := r / 2 * (1 + 2 * ru * rv / F)

/-- Along one null direction the vacuum equations make the mass function stationary. -/
theorem doubleNullMass_hasDerivAt {r ru rv F : ℝ → ℝ} {F' ruv x : ℝ} (hF : F x ≠ 0)
    (hr : HasDerivAt r (ru x) x)
    (hru : HasDerivAt ru (F' / F x * ru x) x)
    (hrv : HasDerivAt rv ruv x)
    (hF' : HasDerivAt F F' x)
    (hCross : r x * ruv + ru x * rv x = -(F x / 2)) :
    HasDerivAt (fun s => doubleNullMass (r s) (ru s) (rv s) (F s)) 0 x := by
  sorry

/-- In a double-null vacuum chart the mass is one constant on the whole rectangle. -/
theorem doubleNullMass_constant {r ru rv ruv F Fu Fv : ℝ → ℝ → ℝ} {u₀ u₁ v₀ v₁ : ℝ}
    (hF : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, F u v ≠ 0)
    (hrU : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, HasDerivAt (fun s => r s v) (ru u v) u)
    (hrV : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, HasDerivAt (fun s => r u s) (rv u v) v)
    (hMixedU : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, HasDerivAt (fun s => rv s v) (ruv u v) u)
    (hMixedV : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, HasDerivAt (fun s => ru u s) (ruv u v) v)
    (hFu : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, HasDerivAt (fun s => F s v) (Fu u v) u)
    (hFv : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁, HasDerivAt (fun s => F u s) (Fv u v) v)
    (hVacuumUU : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      HasDerivAt (fun s => ru s v) (Fu u v / F u v * ru u v) u)
    (hVacuumVV : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      HasDerivAt (fun s => rv u s) (Fv u v / F u v * rv u v) v)
    (hVacuumUV : ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      r u v * ruv u v + ru u v * rv u v = -(F u v / 2)) :
    ∀ u ∈ Icc u₀ u₁, ∀ v ∈ Icc v₀ v₁,
      doubleNullMass (r u v) (ru u v) (rv u v) (F u v) =
        doubleNullMass (r u₀ v₀) (ru u₀ v₀) (rv u₀ v₀) (F u₀ v₀) := by
  sorry

/-- The mass function gives `|∇r|² = -2 r_u r_v / F = 1 - 2 m / r`. -/
theorem gradient_norm_eq_lapse {r ru rv F : ℝ} (hr : r ≠ 0) :
    -2 * ru * rv / F = 1 - 2 * doubleNullMass r ru rv F / r := by
  sorry

end Coelestis.GeneralRelativity
