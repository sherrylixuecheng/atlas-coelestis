import CoelestisStatements.AMOPhysics.FanoOpticalAbsorption

/-!
# AM-52 · Non-affine bands and the optical Fano profile (part of AM-28)

Subtract the on-shell density in the channel integral. A bounded secant
slope at the observation point dominates the remaining integrand even as
the imaginary regulator vanishes. The real shift is the explicit
subtracted integral plus the flat-band logarithm. No affine fit or
constant-width approximation is made. The optical drive is proportional
to the real coupling as in FanoOpticalAbsorption.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology
namespace Coelestis.AMOPhysics

noncomputable def fanoBandShift (a b x : ℝ) (g : ℝ → ℝ) : ℝ :=
  fanoFlatShift a b (g x) x + ∫ u in a..b, (g u - g x) / (x - u)

theorem fano_band_boundary (a b x L : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) (hL : 0 ≤ L)
    (hs : ∀ u ∈ Icc a b, |g u - g x| ≤ L * |x - u|) :
    Tendsto (fun r : ℝ => ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 ((fanoBandShift a b x g : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  sorry

theorem fano_band_optical_profile (a b E d t x L : ℝ) (c : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hcont : Continuous c) (hx : c x ≠ 0) (ht : t ≠ 0)
    (hL : 0 ≤ L) (hs : ∀ u ∈ Icc a b, |c u ^ 2 - c x ^ 2| ≤ L * |x - u|)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hc : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * (A r + t)) :
    let Δ := fanoBandShift a b x (fun u => c u ^ 2)
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d / t + Δ) / Γ
    Tendsto (fun r => -(((d : ℂ) * A r + t * (∫ u in a..b, (c u : ℂ) * ψ r u)).im) /
      (t^2 * Γ)) (𝓝[>] 0) (𝓝 ((q + ε)^2 / (1 + ε^2))) := by
  sorry

end Coelestis.AMOPhysics
