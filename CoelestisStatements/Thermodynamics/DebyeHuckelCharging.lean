import CoelestisStatements.Plasma.DebyeYukawa
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# TH-26 · Debye–Hückel limiting law from test-ion charging

Subtract the bare Coulomb potential from the PL-24 screened profile, and
take the radial limit at the source. With the bulk screening length held fixed
during test-ion charging, integrate that regular potential over the test charge
to obtain the excess chemical potential per ion. Dividing by k_B T gives the
natural logarithm of the activity coefficient and the square-root dependence on
ionic strength using the Debye length convention of Stoodfast. The calculation
assumes the linearized point-ion electrolyte and does not estimate nonlinear or
finite-ion-size corrections.
-/

namespace Coelestis.Thermodynamics

open Filter Topology Coelestis.Plasma Stoodfast.Chemistry.Electrolyte
open MeasureTheory

/-- Regular part at the origin of the screened potential in PL-24. -/
theorem debye_regular_potential (q ε lD : ℝ) :
    Tendsto (fun r => debyeYukawaPotential q ε lD r - (q / ε) / (4 * Real.pi * r))
      (𝓝[>] 0) (𝓝 (-(q / ε / (4 * Real.pi)) / lD)) := by
  sorry

/-- Integrating the regular reaction potential gives the limiting activity law. -/
theorem debye_huckel_ln_activity_of_charging {eps0 epsR kB T NA e I : ℝ}
    (heps0 : 0 < eps0) (hepsR : 0 < epsR) (hk : 0 < kB) (hT : 0 < T)
    (hNA : 0 < NA) (he : 0 < e) (hI : 0 < I) (Q : ℝ) (φreg : ℝ → ℝ)
    (hRegular : ∀ q, Tendsto (fun r => debyeYukawaPotential q (eps0 * epsR)
      (debyeLength eps0 epsR kB T NA e I) r - (q / (eps0 * epsR)) / (4 * Real.pi * r))
      (𝓝[>] 0) (𝓝 (φreg q))) :
    (∫ q in 0..Q, φreg q) / (kB * T) =
      -(Q ^ 2 / (8 * Real.pi * (eps0 * epsR) * (kB * T))) *
        Real.sqrt (2 * NA * e ^ 2 / (eps0 * epsR * kB * T)) * Real.sqrt I := by
  sorry

/-! ## TH-14 · The limiting law from the linearized Poisson–Boltzmann equation

The two results below assemble PL-24 and the charging step above into the Debye–Hückel
limiting law. For every intermediate charge `q` between `0` and the final ionic charge
`z_j e`, the potential around the test ion is only assumed to be a decaying radial solution
of the linearized Poisson–Boltzmann equation of the bulk mixture with displacement flux `q`.
PL-24 identifies it with the screened Yukawa profile. Debye's charging integral of the regular
part at the ion then gives `ln γ_j = -z_j² e² κ / (8 π ε₀ ε_r k_B T)` with
`κ² = 2 e² N_A I / (ε₀ ε_r k_B T)`. For a salt whose ions satisfy `ν₊ z₊ + ν₋ z₋ = 0`, the
mean ionic coefficient `ln γ± = (ν₊ ln γ₊ + ν₋ ln γ₋)/(ν₊ + ν₋)` is
`-|z₊ z₋| e² κ / (8 π ε₀ ε_r k_B T)`, the exponent of Stoodfast's `γ_limiting` (TH-14.1).
Point ions, uniform permittivity and Debye's fixed bulk screening during charging are kept;
nonlinear and finite-size corrections and the statistical-mechanical exactness of the law as
`I → 0` are outside the model.
-/

section LimitingLaw

/-- The family `ψ q` is the test-ion potential during charging up to `Q`: for every charge `q`
between `0` and `Q`, the radial equation of PL-24 for `u(r) = r ψ(r)` holds with the linearized
mixture response, the small-sphere displacement flux is `q`, and the potential decays. -/
def IsLinearizedPBCharging {n : ℕ} (z c : Fin n → ℝ) (eps0 epsR kB T NA e Q : ℝ)
    (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ q ∈ Set.uIcc 0 Q,
    (∃ v : ℝ → ℝ, (∀ r, 0 < r → HasDerivAt (fun s => s * ψ q s) (v r) r) ∧
      ∀ r, 0 < r → HasDerivAt v
        ((-deriv (chargeDensity z c e NA kB T) 0 / (eps0 * epsR)) * (r * ψ q r)) r) ∧
    Tendsto (fun r => (eps0 * epsR) * (-(4 * Real.pi * r ^ 2) * deriv (ψ q) r))
      (𝓝[>] 0) (𝓝 q) ∧
    Tendsto (ψ q) atTop (𝓝 0)

/-- Debye's charging definition of `ln γ`: the work `∫₀^Q φ_reg(q) dq` per ion divided by
`k_B T`, where `φ_reg(q)` is the limit at the ion of the potential minus the bare Coulomb term. -/
noncomputable def chargingLnActivity (eps0 epsR kB T Q : ℝ) (ψ : ℝ → ℝ → ℝ) : ℝ :=
  (∫ q in (0 : ℝ)..Q, limUnder (𝓝[>] (0 : ℝ))
    (fun r => ψ q r - (q / (eps0 * epsR)) / (4 * Real.pi * r))) / (kB * T)

/-- **Debye–Hückel limiting law for one ion** of charge number `z_j` in a neutral mixture,
derived from the linearized Poisson–Boltzmann equation and Debye charging. -/
theorem debye_huckel_limiting_law_ion {n : ℕ} (z c : Fin n → ℝ)
    {eps0 epsR kB T NA e : ℝ} (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB)
    (hT : 0 < T) (hNA : 0 < NA) (he : 0 < e) (hc : ∀ i, 0 ≤ c i)
    (hI : 0 < ionicStrength z c) (hNeutral : ∑ i, z i * c i = 0)
    (zj : ℝ) (ψ : ℝ → ℝ → ℝ)
    (hψ : IsLinearizedPBCharging z c eps0 epsR kB T NA e (zj * e) ψ) :
    chargingLnActivity eps0 epsR kB T (zj * e) ψ =
      -zj ^ 2 * e ^ 2 *
        Real.sqrt (2 * e ^ 2 * NA * ionicStrength z c / (eps0 * epsR * kB * T)) /
        (8 * Real.pi * eps0 * epsR * kB * T) := by
  sorry

/-- **Debye–Hückel limiting law for the mean ionic activity coefficient** of a salt with
stoichiometric numbers `ν₊, ν₋ > 0` and charge numbers obeying `ν₊ z₊ + ν₋ z₋ = 0`, each ion
charged in the same neutral mixture. -/
theorem debye_huckel_limiting_law_mean {n : ℕ} (z c : Fin n → ℝ)
    {eps0 epsR kB T NA e : ℝ} (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB)
    (hT : 0 < T) (hNA : 0 < NA) (he : 0 < e) (hc : ∀ i, 0 ≤ c i)
    (hI : 0 < ionicStrength z c) (hNeutral : ∑ i, z i * c i = 0)
    {zp zm νp νm : ℝ} (hνp : 0 < νp) (hνm : 0 < νm) (hSalt : νp * zp + νm * zm = 0)
    (ψp ψm : ℝ → ℝ → ℝ)
    (hψp : IsLinearizedPBCharging z c eps0 epsR kB T NA e (zp * e) ψp)
    (hψm : IsLinearizedPBCharging z c eps0 epsR kB T NA e (zm * e) ψm) :
    (νp * chargingLnActivity eps0 epsR kB T (zp * e) ψp +
        νm * chargingLnActivity eps0 epsR kB T (zm * e) ψm) / (νp + νm) =
      -|zp * zm| * e ^ 2 *
        Real.sqrt (2 * e ^ 2 * NA * ionicStrength z c / (eps0 * epsR * kB * T)) /
        (8 * Real.pi * eps0 * epsR * kB * T) := by
  sorry

end LimitingLaw

end Coelestis.Thermodynamics
