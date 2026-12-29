import CoelestisStatements.AMOPhysics.FanoGeneralDrive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# AM-28 · Finite-band Fano response with symmetric principal values

One real discrete level couples to one continuum on the finite band `[a, b]`.
The coupling `c` and the independent continuum drive `τ` are continuous.
At the interior observation energy `x`, the real parts for `c²` and `c τ`
are specified by their symmetric principal values. The Poisson limit of
`τ²` supplies its contribution to absorption.

An Abel-weighted primitive gives the real boundary limit on the symmetric
core, with ordinary dominated convergence on the separated tails.
The driven equations then give the normalized Fano profile and outgoing
amplitude at nonzero on-shell continuum drive, and the raw Lorentzian
at zero direct drive. The driven response assumes nonzero on-shell
coupling. See Fano (1961), Sec. 2, Eqs. (19)–(21).

Catalogue: AM-28. Boundary and response proofs by GPT-6.2 Sol medium,
using the general-drive existence theorem by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- The symmetric principal-value prescription on a finite continuum band. -/
def fanoFiniteBandPV (a b x : ℝ) (g : ℝ → ℝ) (P : ℝ) : Prop :=
  Tendsto (fun s : ℝ =>
    (∫ u in a..x - s, g u / (x - u)) + ∫ u in x + s..b, g u / (x - u))
    (𝓝[>] 0) (𝓝 P)

/-- The real symmetric part of the local Cauchy limit under existence of the
signed principal value, without absolute integrability of that secant. -/
theorem fano_local_real_cauchy_of_principal_value (x D L : ℝ) (g : ℝ → ℝ)
    (hD : 0 < D) (hg : Continuous g)
    (hPV : Tendsto (fun s : ℝ => ∫ u in s..D, (g (x - u) - g (x + u)) / u)
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => ∫ s in 0..D, (g (x - s) - g (x + s)) * s / (s ^ 2 + r ^ 2))
      (𝓝[>] 0) (𝓝 L) := by
  sorry

/-- The finite-band Cauchy boundary value when the principal value exists,
including a merely conditionally convergent symmetric secant. -/
theorem fano_band_boundary_conditional_pv (a b x P : ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hg : Continuous g) (hPV : fanoFiniteBandPV a b x g P) :
    Tendsto (fun r : ℝ => ∫ u in a..b, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 ((P : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  sorry

/-- The driven solutions exist, and dividing the absorption by the unperturbed continuum
scale `π τ(x)²` yields Fano's one-resonance profile at an interior energy satisfying
the stated principal-value conditions. -/
theorem fano_general_drive_conditional_pv_band_profile (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + Sct) / (Real.pi * c x * τ x)
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im) /
        (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 ((q + ε) ^ 2 / (1 + ε ^ 2))) := by
  sorry

/-- The normalized outgoing drive converges to the effective one-pole amplitude.
For real couplings and real drives its residue is `q - i`, with imaginary part `-1`. -/
theorem fano_general_drive_conditional_pv_residue (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct)
    (hd : ∀ r : ℝ, 0 < r → ((x : ℂ) + (r : ℂ) * I - E) * A r -
      (∫ u in a..b, (c u : ℂ) * ψ r u) = d)
    (hψ : ∀ r : ℝ, 0 < r → ∀ u : ℝ,
      ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let ε := (x - E - Δ) / Γ
    let q := (d + Sct) / (Real.pi * c x * τ x)
    Tendsto (fun r => 1 + ((c x : ℂ) / (τ x : ℂ)) * A r) (𝓝[>] 0)
      (𝓝 (1 + ((q : ℂ) - I) / ((ε : ℂ) + I))) := by
  sorry

/-- With zero on-shell continuum drive and positive half-width, the raw absorption
is the shifted Lorentzian under the same principal-value conditions. -/
theorem fano_general_drive_conditional_pv_zero_direct_profile (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0) (hτx : τ x = 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct) :
    let X := x - E - Scc
    let Γ := Real.pi * c x ^ 2
    let P := d + Sct
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
        (𝓝[>] 0) (𝓝 (P ^ 2 * Γ / (X ^ 2 + Γ ^ 2))) := by
  sorry

/-- A single family of driven solutions gives the normalized Fano line and outgoing amplitude
when the direct continuum drive is nonzero, and the raw Lorentzian when it vanishes. -/
theorem fano_one_channel_conditional_pv_response (a b E d x Scc Sct : ℝ) (c τ : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hc : Continuous c) (hτ : Continuous τ) (hcx : c x ≠ 0)
    (hscc : fanoFiniteBandPV a b x (fun u => c u ^ 2) Scc)
    (hsct : fanoFiniteBandPV a b x (fun u => c u * τ u) Sct) :
    let Δ := Scc
    let Γ := Real.pi * c x ^ 2
    let X := x - E - Δ
    let P := d + Sct
    let ε := X / Γ
    ∃ (A : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ),
      (∀ r : ℝ, 0 < r → Continuous (ψ r) ∧
        ((x : ℂ) + (r : ℂ) * I - E) * A r - (∫ u in a..b, (c u : ℂ) * ψ r u) = d ∧
        ∀ u : ℝ, ((x : ℂ) + (r : ℂ) * I - u) * ψ r u = (c u : ℂ) * A r + τ u) ∧
      (τ x ≠ 0 →
        let q := P / (Real.pi * c x * τ x)
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im) /
          (Real.pi * τ x ^ 2)) (𝓝[>] 0) (𝓝 ((q + ε) ^ 2 / (1 + ε ^ 2))) ∧
        Tendsto (fun r => 1 + ((c x : ℂ) / (τ x : ℂ)) * A r) (𝓝[>] 0)
          (𝓝 (1 + ((q : ℂ) - I) / ((ε : ℂ) + I)))) ∧
      (τ x = 0 →
        Tendsto (fun r => -(((d : ℂ) * A r + ∫ u in a..b, (τ u : ℂ) * ψ r u).im))
          (𝓝[>] 0) (𝓝 (P ^ 2 * Γ / (X ^ 2 + Γ ^ 2)))) := by
  sorry

end Coelestis.AMOPhysics
