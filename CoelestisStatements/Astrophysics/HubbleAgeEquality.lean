import Lightlike.Cosmology.BigBang

import Mathlib.Tactic

/-!
# When the age equals the Hubble time (AC-14)

For a positive scale factor with `a'' ≤ 0` on `(t₁, t₂)` and `a'(t₀) > 0`, AC-14 gives
`t₀ - t₁ ≤ a(t₀)/a'(t₀)`. Equality holds exactly when `a(t) = a'(t₀)(t - t₁)` on `(t₁, t₀]`, that is
for coasting expansion from `a = 0`. Under Friedmann's second equation this forces `ρ + 3p = 0`
there, so `ρ > 0` alone does not give a strict bound: the flat model `a = t`, `p = -ρ/3`,
`ρ = 3/(8πG t²)` has positive density, obeys the strong energy condition and has age `1/H₀`.

Setting: real functions of time, `Λ = 0`, units `c = 1`, as in `Lightlike.Cosmology`.
Proof sketch: concavity gives `a(t) ≥ a(s) + a'(t₀)(t - s)`; let `s ↓ t₁`; the tangent at `t₀` gives
the reverse inequality when the age is the Hubble time.
Catalogue id: AC-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set Filter Topology Lightlike.Cosmology

namespace Coelestis.Astrophysics

/-- A concave positive scale factor lies above the line of slope `a'(t₀)` through the past end. -/
theorem linear_le_scaleFactor {a : ℝ → ℝ} {t₁ t₂ t₀ t : ℝ}
    (hSmooth : ContDiffOn ℝ 2 a (Ioo t₁ t₂))
    (hConcave : ∀ s ∈ Ioo t₁ t₂, deriv (deriv a) s ≤ 0)
    (hPos : ∀ s ∈ Ioo t₁ t₂, 0 < a s) (ht₀ : t₀ ∈ Ioo t₁ t₂) (ht : t ∈ Ioc t₁ t₀) :
    deriv a t₀ * (t - t₁) ≤ a t := by
  sorry

/-- The age equals the Hubble time exactly for linear expansion from the past end. -/
theorem hubble_age_eq_iff {a : ℝ → ℝ} {t₁ t₂ t₀ : ℝ}
    (hSmooth : ContDiffOn ℝ 2 a (Ioo t₁ t₂))
    (hConcave : ∀ s ∈ Ioo t₁ t₂, deriv (deriv a) s ≤ 0)
    (hPos : ∀ s ∈ Ioo t₁ t₂, 0 < a s) (ht₀ : t₀ ∈ Ioo t₁ t₂) (hExpanding : 0 < deriv a t₀) :
    t₀ - t₁ = a t₀ / deriv a t₀ ↔ ∀ t ∈ Ioc t₁ t₀, a t = deriv a t₀ * (t - t₁) := by
  sorry

/-- Positive density with the strong energy condition does not make the bound strict. -/
theorem coasting_flat_model_attains_hubble_age {Gn t₀ : ℝ} (hG : 0 < Gn) (ht₀ : 0 < t₀) :
    (∀ t ∈ Ioi (0 : ℝ),
      0 < 3 / (8 * Real.pi * Gn * t ^ 2) ∧
      3 / (8 * Real.pi * Gn * t ^ 2) + 3 * (-(3 / (8 * Real.pi * Gn * t ^ 2)) / 3) = 0 ∧
      FirstFriedmann (fun s => s) (fun s => 3 / (8 * Real.pi * Gn * s ^ 2)) 0 0 Gn t ∧
      SecondFriedmann (fun s => s) (fun s => 3 / (8 * Real.pi * Gn * s ^ 2))
        (fun s => -(3 / (8 * Real.pi * Gn * s ^ 2)) / 3) 0 Gn t) ∧
    t₀ - 0 = (fun s : ℝ => s) t₀ / deriv (fun s : ℝ => s) t₀ := by
  sorry

end Coelestis.Astrophysics
