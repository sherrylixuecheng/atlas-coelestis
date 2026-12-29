import CoelestisStatements.ChemicalEngineering.TaylorArisNonuniform
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Taylor–Aris dispersion: product and point releases (CE-12)

`taylor_aris_variance_rate_of_transport_nonuniform` (CE-12.18) gives Taylor's long-time variance
rate `2 (D + a² U² / (48 D))` for any classical solution whose section mass
`∫₀¹ ∫ c(t, x, s) dx ds` equals `1` at some `t₀ > 0`. This module identifies the section mass
from the release.

Setting. As in `TaylorArisTransport`: a classical solution `c(t, x, s)` of
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` for `t > 0` (`s = (r/a)²`, `κ = 4 D / a²`) with axial
decay and an impermeable wall.

Two kinds of release.
* `TaylorArisProductRelease c f g`: the initial profile is a product, `c(0, x, s) = f(x) g(s)` on
  `s ∈ [0, 1]`, with `f` integrable, `c` continuous in `(t, s)` on `[0, ∞) × [0, 1]` for each `x`
  (continuity up to `t = 0`), and `|c(t, x, s)| ≤ G(x)` with an integrable `G` for `t ∈ [0, T]`.
* `TaylorArisPointRelease c`: a release concentrated in the plane `x = 0` (a delta in `x`, with any
  cross-sectional distribution of unit section mass). Since such a `c` is not a classical function
  at `t = 0`, only `t > 0` is used: as `t → 0⁺` the section-integrated axial moments
  `∫₀¹ ∫ x^p c dx ds` converge to those of the delta, `1, 0, 0` for `p = 0, 1, 2`.

Results.
* `taylor_aris_section_mass_of_product_release`: the section mass at every `t > 0` equals
  `∫ f · ∫₀¹ g`.
* `taylor_aris_variance_rate_of_product_release`: if `∫ f · ∫₀¹ g = 1`, the variance rate tends to
  `2 (D + a² U² / (48 D))`.
* `taylor_aris_section_mass_of_point_release`: the section mass at every `t > 0` equals `1`.
* `taylor_aris_variance_rate_of_point_release`: the variance rate of a point release tends to
  `2 (D + a² U² / (48 D))`.

Proof sketch. By CE-12.13 the section mass is constant on `t > 0`. For a product release,
dominated convergence (with the integrable envelope) makes `c₀(t, s) = ∫ c dx` continuous on
`[0, ∞) × [0, 1]`, and again the section mass `∫₀¹ c₀` is right-continuous at `t = 0`, where it
equals `∫₀¹ ∫ f(x) g(s) dx ds = ∫ f · ∫₀¹ g`. For a point release, the section mass tends to `1` as
`t → 0⁺` by assumption. A function that is constant on `(0, ∞)` equals its limit at `0⁺`. The
rates then follow from CE-12.18. Only the zeroth-moment limit of a point release is used.

Not covered: the existence of a classical solution for a given release; convergence of the
concentration itself to the delta (only moments are assumed); the r-coordinate form.

Catalogue: CE-12 (identifies the section mass in CE-12.18 for product and point releases).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- A product initial release `c(0, x, s) = f(x) g(s)` over the cross-section, with `f`
integrable, continuity of `c` in `(t, s)` up to `t = 0`, and an integrable bound on `|c|` uniform
for `t ∈ [0, T]`. -/
structure TaylorArisProductRelease (c : ℝ → ℝ → ℝ → ℝ) (f g : ℝ → ℝ) : Prop where
  initial : ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, c 0 x s = f x * g s
  integrable : Integrable f
  cont : ∀ x : ℝ, ContinuousOn (fun q : ℝ × ℝ => c q.1 x q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
  envelope : ∀ T : ℝ, ∃ G : ℝ → ℝ, Integrable G ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, |c t x s| ≤ G x

/-- A point (delta) release in the plane `x = 0`, described for `t > 0` only: as `t → 0⁺` the
section-integrated axial moments `∫₀¹ ∫ x^p c dx ds` tend to those of the delta, namely `1`, `0`
and `0` for `p = 0, 1, 2`. -/
structure TaylorArisPointRelease (c : ℝ → ℝ → ℝ → ℝ) : Prop where
  mass : Tendsto (fun t => ∫ s in (0 : ℝ)..1, ∫ x, c t x s) (𝓝[>] 0) (𝓝 1)
  first : Tendsto (fun t => ∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) (𝓝[>] 0) (𝓝 0)
  second : Tendsto (fun t => ∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) (𝓝[>] 0) (𝓝 0)

/-- **Section mass of a product release.** For a classical solution of the transport equation with
axial decay and an impermeable wall (`κ ≠ 0`) released as `c(0, x, s) = f(x) g(s)`, continuous up
to `t = 0`, the section mass at every `t > 0` is `∫₀¹ ∫ c(t, x, s) dx ds = ∫ f · ∫₀¹ g`. -/
theorem taylor_aris_section_mass_of_product_release {κ D : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) (hR : TaylorArisProductRelease c f g)
    {t : ℝ} (ht : 0 < t) :
    ∫ s in (0 : ℝ)..1, ∫ x, c t x s = (∫ x, f x) * ∫ s in (0 : ℝ)..1, g s := by
  sorry

/-- **Taylor–Aris variance rate for a product release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, released as
`c(0, x, s) = f(x) g(s)` with `∫ f · ∫₀¹ g = 1` and continuous up to `t = 0`, the time derivative
of the axial variance `∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` tends to `2 (D + a² U² / (48 D))`. -/
theorem taylor_aris_variance_rate_of_product_release {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hR : TaylorArisProductRelease c f g) (hmass : (∫ x, f x) * ∫ s in (0 : ℝ)..1, g s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

/-- **Section mass of a point release.** For a classical solution (for `t > 0`) of the transport
equation with axial decay and an impermeable wall (`κ ≠ 0`) whose section mass tends to `1` as
`t → 0⁺` (a delta release in `x`), the section mass at every `t > 0` is `1`. -/
theorem taylor_aris_section_mass_of_point_release {κ D : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) (hP : TaylorArisPointRelease c)
    {t : ℝ} (ht : 0 < t) : ∫ s in (0 : ℝ)..1, ∫ x, c t x s = 1 := by
  sorry

/-- **Taylor–Aris variance rate for a point release.** For a classical solution (for `t > 0`) of
the transport equation in Poiseuille flow with axial decay and an impermeable wall, released as a
delta in the plane `x = 0` (section-integrated axial moments tending to `1, 0, 0` as `t → 0⁺`), the
time derivative of the axial variance `∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` tends to
`2 (D + a² U² / (48 D))`. -/
theorem taylor_aris_variance_rate_of_point_release {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    (hP : TaylorArisPointRelease c) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

end Coelestis.ChemicalEngineering
