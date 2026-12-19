import Mathlib

/-!
# QF-20 · Invariant measure on a forward massless ray in 1+1 dimensions

On either open null ray write the momentum as (u,±u), with u > 0.
A boost dilates u by exp(t) or exp(−t); both actions generate all positive
dilations. Taking log u therefore turns a locally finite boost-invariant
measure into translation-invariant Lebesgue measure times one constant.
Pushing back gives the unique invariant measure on the ray up to
normalization. The origin, the field-derived positive spectral measure
and higher-dimensional light cones are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Boost invariance and local finiteness force the law on an open null ray
to be a multiple of the pushforward of Lebesgue measure by exp. -/
theorem kl_massless_ray_measure (μ : Measure ℝ)
    (hPos : ∀ᵐ u ∂μ, 0 < u)
    (hFinite : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → μ K < ∞)
    (hBoost : ∀ t : ℝ, μ.map (fun u => Real.exp t * u) = μ) :
    ∃! c : ℝ≥0∞, μ.map Real.log = c • volume ∧ μ = c • volume.map Real.exp := by
  sorry

/-- Null momentum embeddings for the two energy-positive branches.
The sign of the rapidity changes between the branches. -/
theorem kl_massless_ray_boost_coordinates (t u : ℝ) (right : Bool) :
    let p : ℝ × ℝ := (u, if right then u else -u)
    let v := Real.exp (if right then t else -t) * u
    p.1 ^ 2 - p.2 ^ 2 = 0 ∧
      ((Real.exp t * (p.1 + p.2) + Real.exp (-t) * (p.1 - p.2)) / 2,
       (Real.exp t * (p.1 + p.2) - Real.exp (-t) * (p.1 - p.2)) / 2) =
        (v, if right then v else -v) := by
  sorry

end Coelestis.QuantumFieldTheory
