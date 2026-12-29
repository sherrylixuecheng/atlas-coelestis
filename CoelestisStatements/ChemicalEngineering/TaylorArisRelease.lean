import CoelestisStatements.ChemicalEngineering.TaylorArisTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Taylor–Aris dispersion: uniform zeroth moment from a uniform release (CE-12)

This module removes the hypothesis `hMass` (`∫ c dx = 1` for all `t > 0`, `s ∈ [0, 1]`) of
`taylor_aris_variance_rate_of_transport` (CE-12.10) in favour of an explicit uniform initial
release.

Setting. As in `TaylorArisTransport`: a classical solution `c(t, x, s)` of
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` for `t > 0` with axial decay and an impermeable
wall, here with `κ > 0`. The release, collected in `TaylorArisUniformRelease`, is:
* the initial profile is uniform over the cross-section: `c(0, x, s) = f(x)` for `s ∈ [0, 1]`;
* it is normalized: `∫ f = 1`;
* for each `x`, `c` is continuous in `(t, s)` on `[0, ∞) × [0, 1]` (continuity up to `t = 0`);
* `|c(t, x, s)| ≤ g(x)` with an integrable `g` for `t ∈ [0, T]`, `s ∈ [0, 1]`, for every `T`.

Results.
* `taylor_aris_uniform_mass_of_release`: `∫ c(t, x, s) dx = 1` for all `t > 0` and `s ∈ [0, 1]`.
* `taylor_aris_variance_rate_of_release`: CE-12.10 with `hMass` discharged: the axial variance
  growth rate tends to `2 (D + a² U² / (48 D))`.

Proof sketch. By CE-12.7 the zeroth moment `c₀ = ∫ c dx` solves `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)` with no
wall flux. Integration by parts in `s` gives, for `E(t) = ∫₀¹ (c₀ - 1)² ds`,
`E'(t) = -2 κ ∫₀¹ s (∂ₛ c₀)² ds ≤ 0`, so `E` is antitone on `(0, ∞)`. Dominated convergence gives
continuity of `c₀` on `[0, ∞) × [0, 1]` with `c₀(0, s) = ∫ f = 1`, hence `E(t) → E(0) = 0` as
`t → 0⁺`. So `E ≡ 0` and, by continuity, `c₀ ≡ 1` on `[0, 1]`.

Not covered: point (delta) releases, whose initial data are not functions; nonuniform releases.

Catalogue: CE-12 (removes `hMass` of CE-12.8–CE-12.10).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- A uniform, normalized initial release `f` for the concentration `c`: `c(0, x, s) = f(x)` over
the whole cross-section, `∫ f = 1`, continuity in `(t, s)` up to `t = 0`, and an integrable bound
on `|c|` uniform for `t ∈ [0, T]`. -/
structure TaylorArisUniformRelease (c : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  initial : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, c 0 x s = f x
  mass : ∫ x, f x = 1
  cont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => c q.1 x q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  envelope : ∀ T : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |c t x s| ≤ g x

/-- **Uniform zeroth moment from a uniform release.** For a classical solution of the transport
equation with axial decay and an impermeable wall (`κ > 0`), released uniformly over the
cross-section with unit mass and continuous up to `t = 0`, the zeroth axial moment stays uniform
and normalized: `∫ c(t, x, s) dx = 1` for all `t > 0` and `s ∈ [0, 1]`. -/
theorem taylor_aris_uniform_mass_of_release {κ D : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) (hR : TaylorArisUniformRelease c f) :
    ∀ t : ℝ, 0 < t → ∀ s ∈ Icc (0 : ℝ) 1, ∫ x, c t x s = 1 := by
  sorry

/-- **Taylor–Aris variance rate from a uniform release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, released uniformly
over the cross-section with unit mass, the time derivative of the axial variance
`∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` of the solute cloud tends to `2 (D + a² U² / (48 D))`.
This is CE-12.10 with `hMass` discharged. -/
theorem taylor_aris_variance_rate_of_release {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hR : TaylorArisUniformRelease c f) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

end Coelestis.ChemicalEngineering
