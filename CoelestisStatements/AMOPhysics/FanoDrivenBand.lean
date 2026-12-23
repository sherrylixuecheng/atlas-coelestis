import CoelestisStatements.AMOPhysics.FanoBandBoundary

/-!
# AM-28 · Existence of the driven channel solution and its absorption limit

For a continuous real coupling on a finite band the upper-half-plane
self-energy has nonpositive imaginary part. The Schur denominator is
therefore nonzero. Construct the discrete and continuum amplitudes for
every positive regulator and apply the subtracted boundary formula.
The drive is proportional to the continuum coupling and the spectral
density has a bounded secant slope at the interior observation energy.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

theorem fano_driven_band_exists (a b E d t : ℝ) (c : ℝ → ℝ)
    (hab : a ≤ b) (hcont : Continuous c) (z : ℂ) (hz : 0 < z.im) :
    ∃ (A : ℂ) (ψ : ℝ → ℂ), Continuous ψ ∧
      (z - E) * A - (∫ u in a..b, (c u : ℂ) * ψ u) = d ∧
      ∀ u : ℝ, (z - (u : ℂ)) * ψ u = (c u : ℂ) * (A + t) := by
  sorry

theorem fano_driven_band_profile (a b E d t x L : ℝ) (c : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hcont : Continuous c) (hx : c x ≠ 0) (ht : t ≠ 0)
    (hL : 0 ≤ L) (hs : ∀ u ∈ Icc a b, |c u ^ 2 - c x ^ 2| ≤ L * |x - u|) :
    let Δ := fanoBandShift a b x (fun u => c u ^ 2)
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t)) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
        (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  sorry

end Coelestis.AMOPhysics
