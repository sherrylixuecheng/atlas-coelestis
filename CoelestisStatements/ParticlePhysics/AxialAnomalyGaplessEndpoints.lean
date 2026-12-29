import CoelestisStatements.ParticlePhysics.AxialAnomalySpectralFlow

/-!
# Exponentially regulated axial charge with zero-mode endpoints

Catalogue id: PP-62, related parent PP-10. Written by GPT-6.2 Sol medium.
Reuses the exponential regulator, gapped charge limits and counted lowest Landau level
from `AxialAnomalySpectralFlow` (Claude Opus 5.5 medium).

For massless fermions on a circle of positive length with frozen strictly negative-energy
initial occupations, the regularized charge changes apply even when a momentum level is
exactly zero at an endpoint. At integer measured phase the two geometric tails cancel;
the unoccupied zero mode contributes −1/2 to each sector of the reference vacuum. The
finite interval between occupation thresholds supplies the remaining contribution.
Integration of the electric field and the counted Landau degeneracy give the longitudinal
and uniform parallel-field forms. The T⁴ operator on the full smooth twisted-periodic
domain and the local axial-current divergence equation lie outside this module.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.ParticlePhysics

theorem regularized_axial_and_vector_change_all_endpoints {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    Tendsto (regAxialChange e L A₀ A₁) (𝓝[>] 0) (𝓝 (-(e * L * (A₁ - A₀) / Real.pi))) ∧
    Tendsto (fun a => (regRightCharge e L A₀ A₁ a + regLeftCharge e L A₀ A₁ a) -
      (regRightCharge e L A₀ A₀ a + regLeftCharge e L A₀ A₀ a)) (𝓝[>] 0) (𝓝 0) :=
  sorry

theorem regularized_vector_charge_all_endpoints {e L : ℝ} (hL : 0 < L) (A₀ A₁ : ℝ) :
    Tendsto (fun a => regRightCharge e L A₀ A₁ a + regLeftCharge e L A₀ A₁ a) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A₀⌉ : ℝ) - (⌊fluxPhase e L A₀⌋ : ℝ) - 1)) :=
  sorry

theorem regularized_axial_anomaly_electric_field_all_endpoints {e L : ℝ} (hL : 0 < L) (A E : ℝ → ℝ)
    (t₀ t₁ : ℝ) (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁) :
    Tendsto (regAxialChange e L (A t₀) (A t₁)) (𝓝[>] 0)
      (𝓝 (e / Real.pi * L * ∫ t in t₀..t₁, E t)) :=
  sorry

theorem regularized_axial_anomaly_landau_all_endpoints {e B Lx Ly Lz : ℝ} (hLx : 0 < Lx)
    (hLz : 0 < Lz) (N : ℕ) (hN : 0 < N) (hFluxB : e * B * Lx * Ly = 2 * Real.pi * N)
    (A E : ℝ → ℝ) (t₀ t₁ : ℝ)
    (hField : ∀ t, HasDerivAt A (-E t) t) (hInt : IntervalIntegrable E volume t₀ t₁) :
    Tendsto (fun δ => ((landauGuidingCentres e B Lx Ly).ncard : ℝ) *
        regAxialChange e Lz (A t₀) (A t₁) δ) (𝓝[>] 0)
      (𝓝 (e ^ 2 * B * (Lx * Ly * Lz) / (2 * Real.pi ^ 2) * ∫ t in t₀..t₁, E t)) :=
  sorry

theorem regularized_vacuum_axial_charge_all_endpoints {e L : ℝ} (hL : 0 < L) (A : ℝ) :
    Tendsto (fun a => regRightCharge e L A A a - regLeftCharge e L A A a) (𝓝[>] 0)
      (𝓝 ((⌈fluxPhase e L A⌉ : ℝ) + (⌊fluxPhase e L A⌋ : ℝ) - 2 * fluxPhase e L A)) :=
  sorry

end Coelestis.ParticlePhysics
