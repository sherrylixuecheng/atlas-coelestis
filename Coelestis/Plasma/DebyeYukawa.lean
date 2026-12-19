import Stoodfast.Chemistry.Electrolyte
import Coelestis.NuclearPhysics.Yukawa

/-!
# PL-24 · Three-dimensional Debye screening of a point charge

A finite mixture of Boltzmann species at common temperature T has bulk molar
concentrations c and charge numbers z. Assume nonnegative concentrations, bulk
electroneutrality, positive ionic strength and positive physical constants. The
uniform permittivity is ε = eps0 * epsR and the Debye length λ uses Stoodfast's
molar convention, with number densities N_A cᵢ.

The linearized Poisson–Boltzmann model replaces the mobile charge density ρ(ψ)
by its first-order term ρ'(0) ψ. Stoodfast's derivative gives the inverse squared
Debye length. NP-05 supplies the Laplacian, flux and decay of the normalized
Yukawa profile Q exp(-r / λ)/(4 π ε r) around a test charge Q at the origin.
For radial solutions the equation for u = r ψ and decay give the Yukawa form up
to scale, and the small-sphere flux of the electric displacement fixes that scale.

The point source is imposed by the radial flux limit. The distributional equation,
nonlinear Poisson–Boltzmann theory and the accuracy of the linearization are outside
this model.
-/

namespace Coelestis.Plasma

open Filter Topology InnerProductSpace Laplacian Stoodfast.Chemistry.Electrolyte
open scoped BigOperators
open Coelestis.NuclearPhysics

/-- Screened electrostatic potential of charge Q at distance r > 0. -/
noncomputable def debyeYukawaPotential (Q ε lD r : ℝ) : ℝ :=
  (Q / ε) * Real.exp (-((1 / lD) * r)) / (4 * Real.pi * r)

/-- Bulk neutrality gives zero mobile charge at zero potential, and the slope determines
the inverse squared Debye length. -/
theorem debye_linearized_charge_response {n : ℕ} (z c : Fin n → ℝ)
    {eps0 epsR kB T NA e : ℝ} (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB)
    (hT : 0 < T) (hNA : 0 < NA) (he : 0 < e) (_hc : ∀ i, 0 ≤ c i)
    (hI : 0 < ionicStrength z c) (hNeutral : ∑ i, z i * c i = 0) :
    chargeDensity z c e NA kB T 0 = 0 ∧
      -deriv (chargeDensity z c e NA kB T) 0 / (eps0 * epsR) =
        (1 / debyeLength eps0 epsR kB T NA e (ionicStrength z c)) ^ 2 := by
  refine ⟨chargeDensity_zero z c e NA kB T hNeutral, ?_⟩
  rw [(chargeDensity_hasDerivAt_zero z c e NA kB T).deriv, neg_neg, div_pow, one_pow,
    debyeLength_sq h0 hR hk hT hNA he hI]
  field_simp

/-- The normalized Yukawa profile solves the three-dimensional linearized Poisson–Boltzmann
equation away from the origin, with small-sphere displacement flux Q and decay at infinity. -/
theorem debye_yukawa_solution {n : ℕ} (z c : Fin n → ℝ) (Q : ℝ)
    {eps0 epsR kB T NA e : ℝ} (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB)
    (hT : 0 < T) (hNA : 0 < NA) (he : 0 < e) (hc : ∀ i, 0 ≤ c i)
    (hI : 0 < ionicStrength z c) (hNeutral : ∑ i, z i * c i = 0) :
    let ε := eps0 * epsR
    let ψ := debyeYukawaPotential Q ε (debyeLength eps0 epsR kB T NA e (ionicStrength z c))
    (∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 →
      Δ (fun y : EuclideanSpace ℝ (Fin 3) => ψ ‖y‖) x =
        (-deriv (chargeDensity z c e NA kB T) 0 / ε) * ψ ‖x‖) ∧
    Tendsto (fun r => ε * (-(4 * Real.pi * r ^ 2) * deriv ψ r)) (𝓝[>] 0) (𝓝 Q) ∧
    Tendsto ψ atTop (𝓝 0) := by
  dsimp only
  have hε : 0 < eps0 * epsR := mul_pos h0 hR
  have hlD : 0 < debyeLength eps0 epsR kB T NA e (ionicStrength z c) :=
    Real.sqrt_pos.mpr (by positivity)
  have hResponse := (debye_linearized_charge_response z c h0 hR hk hT hNA he hc hI hNeutral).2
  set μ := 1 / debyeLength eps0 epsR kB T NA e (ionicStrength z c)
  refine ⟨?_, ?_, tendsto_yukawa _ (one_div_pos.mpr hlD)⟩
  · intro x hx
    rw [hResponse]
    have hPDE := yukawa_laplacian_kleinGordon (Q / (eps0 * epsR)) μ hx
    change Δ (fun y : EuclideanSpace ℝ (Fin 3) => yukawa (Q / (eps0 * epsR)) μ ‖y‖) x =
      μ ^ 2 * yukawa (Q / (eps0 * epsR)) μ ‖x‖
    linarith
  · have hFlux := (yukawa_flux_tendsto (Q / (eps0 * epsR)) μ).const_mul (eps0 * epsR)
    rwa [mul_div_cancel₀ Q hε.ne'] at hFlux

/-- The decaying radial linearized solution is fixed by the point-charge flux.
The hypotheses hU and hV express the radial equation for u(r) = r ψ(r). -/
theorem debye_yukawa_unique {n : ℕ} (z c : Fin n → ℝ) (Q : ℝ)
    {eps0 epsR kB T NA e : ℝ} (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB)
    (hT : 0 < T) (hNA : 0 < NA) (he : 0 < e) (hc : ∀ i, 0 ≤ c i)
    (hI : 0 < ionicStrength z c) (hNeutral : ∑ i, z i * c i = 0)
    {ψ v : ℝ → ℝ}
    (hU : ∀ r, 0 < r → HasDerivAt (fun s => s * ψ s) (v r) r)
    (hV : ∀ r, 0 < r → HasDerivAt v
      ((-deriv (chargeDensity z c e NA kB T) 0 / (eps0 * epsR)) * (r * ψ r)) r)
    (hFlux : Tendsto (fun r => (eps0 * epsR) * (-(4 * Real.pi * r ^ 2) * deriv ψ r))
      (𝓝[>] 0) (𝓝 Q))
    (hDecay : Tendsto ψ atTop (𝓝 0)) :
    ∀ r, 0 < r → ψ r =
      debyeYukawaPotential Q (eps0 * epsR) (debyeLength eps0 epsR kB T NA e (ionicStrength z c)) r := by
  have hε : 0 < eps0 * epsR := mul_pos h0 hR
  have hlD : 0 < debyeLength eps0 epsR kB T NA e (ionicStrength z c) :=
    Real.sqrt_pos.mpr (by positivity)
  have hResponse := (debye_linearized_charge_response z c h0 hR hk hT hNA he hc hI hNeutral).2
  set μ := 1 / debyeLength eps0 epsR kB T NA e (ionicStrength z c)
  simp only [hResponse] at hV
  obtain ⟨g, hProfile⟩ := yukawa_unique (one_div_pos.mpr hlD) hU hV hDecay
  have hNormalized := (yukawa_flux_tendsto g μ).const_mul (eps0 * epsR)
  have hFlux' : Tendsto (fun r => (eps0 * epsR) * (-(4 * Real.pi * r ^ 2) * deriv ψ r))
      (𝓝[>] 0) (𝓝 ((eps0 * epsR) * g)) := by
    refine hNormalized.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have heq : ψ =ᶠ[𝓝 r] yukawa g μ := by
      filter_upwards [lt_mem_nhds hr] with s hs using hProfile s hs
    rw [heq.deriv_eq]
  have hg : g = Q / (eps0 * epsR) :=
    (eq_div_iff_mul_eq hε.ne').mpr (by
      simpa only [mul_comm g] using tendsto_nhds_unique hFlux' hFlux)
  intro r hr
  change ψ r = yukawa (Q / (eps0 * epsR)) μ r
  rw [hProfile r hr, hg]

end Coelestis.Plasma
