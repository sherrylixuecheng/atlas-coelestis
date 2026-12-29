import CoelestisStatements.ChemicalEngineering.TaylorArisTransport
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor–Aris dispersion with a radially nonuniform release (CE-12)

Rounds 1–3 assume a release that is uniform over the cross-section, so that the zeroth axial
moment `c₀(t, s) = ∫ c(t, x, s) dx` is identically `1`. This module drops that assumption.

Setting. As in `TaylorArisTransport`: a classical solution `c(t, x, s)` of
`∂ₜ c + u(s) ∂ₓ c = κ ∂ₛ (s ∂ₛ c) + D ∂ₓ² c` (`s = (r/a)²`, `κ = 4 D / a²`) with axial decay and
an impermeable wall, now with an arbitrary initial profile, e.g. `c(0, x, s) = f(x) g(s)` with a
nonconstant `g`. The section mass `∫₀¹ c₀ ds` is the `s`-weighted (equivalently cross-sectional
area-weighted, since `ds = 2 r dr / a²`) total amount of solute.

Results.
* `taylor_aris_section_mass_conserved`: `∫₀¹ ∫ c(t, x, s) dx ds` is the same for all `t > 0`.
* `taylor_aris_zeroth_moment_relaxation`: `c₀(t, ·)` relaxes exponentially in `L²(0, 1)` to its
  mean `M`: `∫₀¹ (c₀(t) - M)² ≤ e^{-2 κ (t - t₀)} ∫₀¹ (c₀(t₀) - M)²` for `0 < t₀ ≤ t`.
* `taylor_aris_variance_rate_of_nonuniform_moments`: for Aris's radial moment equations with a
  nonuniform zeroth moment of unit mass, `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)`,
  `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u c₀`, `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D c₀`, the variance growth
  rate `d/dt (m₂ - m₁²)` tends to `2 (D + a² U² / (48 D))` as `t → ∞`. This is an asymptotic
  statement; at finite times the rate differs from Taylor's value.
* `taylor_aris_first_moment_equation_nonuniform`, `taylor_aris_second_moment_equation_nonuniform`:
  these two moment equations follow from the transport equation for any release.
* `taylor_aris_variance_rate_of_transport_nonuniform`: hence, for any classical solution with
  unit section mass, the variance rate tends to `2 (D + a² U² / (48 D))`.

Proof sketch. The diffusion term integrates to zero (no flux at axis and wall), so the section
mass is constant. For `E₀ = ∫ (c₀ - M)²`, integration by parts gives `E₀' = -2 κ ∫ s (∂ₛ c₀)²`,
and the weighted Poincaré (Wirtinger-type) inequality `∫₀¹ h² ≤ ∫₀¹ s (h')²` for zero-mean `h`
on `[0, 1]` — the inequality for the operator `∂ₛ (s ∂ₛ ·)` with first nonzero Neumann
eigenvalue `≥ 1` — gives `E₀' ≤ -2 κ E₀`. With `ρ = c₀ - 1` and `h = c₁ - m₁ - B` (`B` the
steady corrector), `∂ₜ h = κ ∂ₛ (s ∂ₛ h) + u ρ - ∫ u ρ`, so
`(∫ h²)' = -2 κ ∫ s (∂ₛ h)² + 2 ∫ h u ρ ≤ -κ ∫ h² + (4 U² / κ) E₀`, which forces `∫ h² → 0`.
The rate is `2 (D + ∫ (u - U) c₁ - m₁ ∫ u ρ)`; the shear moment tends to its corrector value as
in round 1, and `m₁ ∫ u ρ → 0` because `m₁` grows at most linearly while `∫ u ρ = O(e^{-κ t})`.

Not covered: identifying the mean `M` with the initial mass `∫ f ∫ g` (needs continuity up to `t = 0`), point
releases, and convergence of the full concentration profile.

Catalogue: CE-12 (extends CE-12.6 and CE-12.11–CE-12.12 to nonuniform releases).
-/

set_option autoImplicit false

open Filter Set Function MeasureTheory
open scoped Topology Interval

namespace Coelestis.ChemicalEngineering

/-- **Conservation of section mass.** For a classical solution of the transport equation with
axial decay and an impermeable wall (`κ ≠ 0`), the total amount of solute
`∫₀¹ ∫ c(t, x, s) dx ds` is the same at all times `t > 0`, whatever the initial profile. -/
theorem taylor_aris_section_mass_conserved {κ D : ℝ} (hκ : κ ≠ 0) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) :
    ∫ s in (0 : ℝ)..1, ∫ x, c t₁ x s = ∫ s in (0 : ℝ)..1, ∫ x, c t₂ x s := by
  sorry

/-- **Relaxation of the zeroth moment.** For a classical solution of the transport equation with
axial decay and an impermeable wall (`κ > 0`) and an arbitrary initial profile, the
cross-sectional profile `c₀(t, s) = ∫ c(t, x, s) dx` relaxes exponentially in `L²(0, 1)` to its
mean `M = ∫₀¹ c₀(t₀, s) ds` (the same for every `t₀ > 0`):
`∫₀¹ (c₀(t) - M)² ≤ e^{-2 κ (t - t₀)} ∫₀¹ (c₀(t₀) - M)²` for `0 < t₀ ≤ t`. -/
theorem taylor_aris_zeroth_moment_relaxation {κ D : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D u c ct cx cxx cs cf) {t₀ t : ℝ} (ht₀ : 0 < t₀)
    (ht : t₀ ≤ t) :
    ∫ s in (0 : ℝ)..1, ((∫ x, c t x s) - ∫ σ in (0 : ℝ)..1, ∫ x, c t₀ x σ) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, ((∫ x, c t₀ x s) - ∫ σ in (0 : ℝ)..1, ∫ x, c t₀ x σ) ^ 2) *
        Real.exp (-(2 * κ * (t - t₀))) := by
  sorry

/-- **Taylor–Aris variance rate with a nonuniform zeroth moment.** For Aris's radial moment
equations in Poiseuille flow with a cross-sectionally nonuniform zeroth moment `c₀` of unit
section mass, `∂ₜ c₀ = κ ∂ₛ (s ∂ₛ c₀)`, `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u c₀`,
`∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u c₁ + 2 D c₀` (`κ = 4 D / a²`, no wall flux), the time derivative of
the axial variance `∫₀¹ c₂ ds - (∫₀¹ c₁ ds)²` tends to `2 (D + a² U² / (48 D))` as `t → ∞`.
With `c₀ ≡ 1` this is CE-12.6. -/
theorem taylor_aris_variance_rate_of_nonuniform_moments {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c₀ c₀t c₀s c₁ c₁t c₁s c₂ c₂t c₂s : ℝ → ℝ → ℝ}
    (h₀ : TaylorArisRadialMoment (4 * D / a ^ 2) (fun _ _ => 0) c₀ c₀t c₀s)
    (h₁ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => (U + taylorArisShear U s) * c₀ t s) c₁ c₁t c₁s)
    (h₂ : TaylorArisRadialMoment (4 * D / a ^ 2)
      (fun t s => 2 * (U + taylorArisShear U s) * c₁ t s + 2 * D * c₀ t s) c₂ c₂t c₂s)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hnorm : ∫ s in (0 : ℝ)..1, c₀ t₀ s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, c₂ t s) - (∫ s in (0 : ℝ)..1, c₁ t s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

/-- **First radial moment equation, nonuniform release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, the first axial
moment `c₁ = ∫ x c dx` solves `∂ₜ c₁ = κ ∂ₛ (s ∂ₛ c₁) + u(s) c₀` with no wall flux, where
`c₀ = ∫ c dx` need not be uniform (Aris's equation, p = 1). -/
theorem taylor_aris_first_moment_equation_nonuniform {κ D U : ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf) :
    TaylorArisRadialMoment κ (fun t s => (U + taylorArisShear U s) * ∫ x, c t x s)
      (fun t s => ∫ x, x * c t x s) (fun t s => ∫ x, x * ct t x s)
      (fun t s => ∫ x, x * cs t x s) := by
  sorry

/-- **Second radial moment equation, nonuniform release.** Under the hypotheses of the first, the
second axial moment `c₂ = ∫ x² c dx` solves `∂ₜ c₂ = κ ∂ₛ (s ∂ₛ c₂) + 2 u(s) c₁ + 2 D c₀` with no
wall flux (Aris's equation, p = 2). -/
theorem taylor_aris_second_moment_equation_nonuniform {κ D U : ℝ}
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution κ D (fun s => U + taylorArisShear U s) c ct cx cxx cs cf) :
    TaylorArisRadialMoment κ
      (fun t s => 2 * (U + taylorArisShear U s) * (∫ x, x * c t x s) + 2 * D * ∫ x, c t x s)
      (fun t s => ∫ x, x ^ 2 * c t x s) (fun t s => ∫ x, x ^ 2 * ct t x s)
      (fun t s => ∫ x, x ^ 2 * cs t x s) := by
  sorry

/-- **Taylor–Aris variance rate for a nonuniform release.** For a classical solution of the
transport equation in Poiseuille flow with axial decay and an impermeable wall, with any initial
profile of unit section mass (`∫₀¹ ∫ c dx ds = 1` at one time `t₀ > 0`, hence at all), the time
derivative of the axial variance `∫₀¹ ∫ x² c dx ds - (∫₀¹ ∫ x c dx ds)²` tends to
`2 (D + a² U² / (48 D))` as `t → ∞`. -/
theorem taylor_aris_variance_rate_of_transport_nonuniform {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    {c ct cx cxx cs cf : ℝ → ℝ → ℝ → ℝ}
    (hc : TaylorArisAxialSolution (4 * D / a ^ 2) D (fun s => U + taylorArisShear U s)
      c ct cx cxx cs cf)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hnorm : ∫ s in (0 : ℝ)..1, ∫ x, c t₀ x s = 1) :
    Tendsto (deriv fun t => (∫ s in (0 : ℝ)..1, ∫ x, x ^ 2 * c t x s) -
        (∫ s in (0 : ℝ)..1, ∫ x, x * c t x s) ^ 2)
      atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  sorry

end Coelestis.ChemicalEngineering
