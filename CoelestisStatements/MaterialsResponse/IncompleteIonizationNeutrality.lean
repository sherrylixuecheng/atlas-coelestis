import Mathlib
import CoelestisStatements.MaterialsResponse.MassAction

/-!
# Charge neutrality with band-edge carriers and partially ionized dopants (MR-13)

Setting: a nondegenerate semiconductor at thermal energy `θ = k_B T > 0`. Electrons and holes
follow Boltzmann statistics about their band edges,
`n(E) = N_c exp(-(E_c - E)/θ)` and `p(E) = N_v exp(-(E - E_v)/θ)`, with effective densities of
states `N_c, N_v > 0`; these are `electronDensity` and `holeDensity` of MR-12 (`MassAction`),
imported so that the band carriers are the same definitions as in the mass-action law.
Donors (density `N_D ≥ 0`, level `E_D`, degeneracy factor `g_D > 0`) and
acceptors (density `N_A ≥ 0`, level `E_A`, degeneracy factor `g_A > 0`) are ionized according to
the standard occupation laws
`N_D⁺(E) = N_D / (1 + g_D exp((E - E_D)/θ))` and `N_A⁻(E) = N_A / (1 + g_A exp((E_A - E)/θ))`.

Proved: the charge imbalance `n + N_A⁻ - p - N_D⁺` is strictly increasing in the Fermi level, and
the neutrality condition `n + N_A⁻ = p + N_D⁺` has exactly one solution `E_F`. No ordering of the
levels `E_v, E_A, E_D, E_c` and no relation between the parameters is assumed.

Version: Boltzmann (nondegenerate) band carriers with explicit `N_c, N_v`, single donor and single
acceptor level with incomplete ionization. This removes the fully ionized, `N_c = N_v`
restriction of MR-25.

Proof sketch: `n` and `N_A⁻` increase and `p` and `N_D⁺` decrease, with `n` strictly increasing.
Explicit levels far above and below the band edges give a positive and a negative imbalance, using
`exp z ≥ z + 1`; continuity and the intermediate value theorem give a root, and strict
monotonicity makes it unique.

Fermi–Dirac (degenerate) band statistics with `n` and `p` derived from a parabolic density of
states are treated in the appended section at the end of this file.
Not covered: several dopant levels, compensation by deep traps, and explicit formulas for `E_F`.
Catalogue id: MR-13 (remaining gap). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Ionized (empty) donor density for a donor level `ED` with degeneracy factor `gD`. -/
noncomputable def ionizedDonorDensity (ND gD ED θ E : ℝ) : ℝ :=
  ND / (1 + gD * Real.exp ((E - ED) / θ))

/-- Ionized (occupied) acceptor density for an acceptor level `EA` with degeneracy factor `gA`. -/
noncomputable def ionizedAcceptorDensity (NA gA EA θ E : ℝ) : ℝ :=
  NA / (1 + gA * Real.exp ((EA - E) / θ))

/-- The net negative minus positive charge density `n + N_A⁻ - p - N_D⁺` is strictly increasing
in the Fermi level. -/
theorem chargeImbalance_strictMono {Nc Nv Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hNc : 0 < Nc) (hNv : 0 < Nv) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    StrictMono (fun E => electronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E -
      holeDensity Nv Ev E θ - ionizedDonorDensity ND gD ED θ E) := by
  sorry

/-- **Charge neutrality fixes a unique Fermi level.** With Boltzmann band carriers and partially
ionized donors and acceptors, exactly one Fermi level satisfies `n + N_A⁻ = p + N_D⁺`. -/
theorem charge_neutrality_fermi_level_existsUnique {Nc Nv Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hNc : 0 < Nc) (hNv : 0 < Nv) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    ∃! E : ℝ, electronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E =
      holeDensity Nv Ev E θ + ionizedDonorDensity ND gD ED θ E := by
  sorry

end Coelestis.MaterialsResponse

-- ==== appended: R-DF18-MR13-16-44 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Fermi–Dirac band carriers (MR-13 restore)

Setting: a parabolic band with density of states `A √(ε − E_band)` and Fermi–Dirac occupation at
thermal energy `θ > 0`. `fermiDiracCarrierDensity A θ η = ∫₀^∞ A √x / (1 + exp((x − η)/θ)) dx`
is the carrier density, with `x` the carrier kinetic energy measured from the band edge and `η`
the depth of the Fermi level into the band: `η = E_F − E_c` for electrons (`A = A_c`) and
`η = E_v − E_F` for holes (`A = A_v`). Up to the factor `A θ^{3/2} Γ(3/2)` this is the complete
Fermi–Dirac integral `F_{1/2}(η/θ)`. No Boltzmann (nondegenerate) approximation is made.

Proved: the carrier density is continuous, strictly increasing and unbounded in `η`; the charge
imbalance `n + N_A⁻ − p − N_D⁺` with the dopant laws above is strictly increasing in `E_F`; and
`n + N_A⁻ = p + N_D⁺` has exactly one solution `E_F`.

Proof sketch: the integrand is bounded by `A e^{M/θ} √x e^{−x/θ}` for `η ≤ M`, which is integrable
on `(0, ∞)`; dominated convergence gives continuity, a pointwise strict inequality on `(0, ∞)`
gives strict monotonicity, and the bound `≥ A/2` on `[1, η]` gives unboundedness. The
intermediate value theorem and strict monotonicity then fix the neutral level.
-/

namespace Coelestis.MaterialsResponse

open Filter MeasureTheory

/-- Carrier density of a parabolic band with Fermi–Dirac occupation,
`∫₀^∞ A √x / (1 + exp((x − η)/θ)) dx`, where `x ≥ 0` is the kinetic energy above the band edge and
`η` the depth of the Fermi level into the band. -/
noncomputable def fermiDiracCarrierDensity (A θ η : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), A * Real.sqrt x / (1 + Real.exp ((x - η) / θ))

/-- The Fermi–Dirac carrier density is strictly increasing in the Fermi-level depth `η`. -/
theorem fermiDiracCarrierDensity_strictMono {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    StrictMono (fermiDiracCarrierDensity A θ) := by
  sorry

/-- The Fermi–Dirac carrier density is continuous in the Fermi-level depth `η`. -/
theorem fermiDiracCarrierDensity_continuous {A θ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ) :
    Continuous (fermiDiracCarrierDensity A θ) := by
  sorry

/-- The Fermi–Dirac carrier density grows without bound as the Fermi level enters the band. -/
theorem fermiDiracCarrierDensity_tendsto_atTop {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ) :
    Tendsto (fermiDiracCarrierDensity A θ) atTop atTop := by
  sorry

/-- With Fermi–Dirac band carriers the charge imbalance `n + N_A⁻ − p − N_D⁺` is strictly
increasing in the Fermi level. -/
theorem fermiDirac_chargeImbalance_strictMono {Ac Av Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hAc : 0 < Ac) (hAv : 0 < Av) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    StrictMono (fun E => fermiDiracCarrierDensity Ac θ (E - Ec) +
      ionizedAcceptorDensity NA gA EA θ E - fermiDiracCarrierDensity Av θ (Ev - E) -
      ionizedDonorDensity ND gD ED θ E) := by
  sorry

/-- **Charge neutrality fixes a unique Fermi level (Fermi–Dirac carriers).** With parabolic
bands, Fermi–Dirac occupation and partially ionized donors and acceptors, exactly one Fermi level
satisfies `n + N_A⁻ = p + N_D⁺`. -/
theorem fermiDirac_charge_neutrality_existsUnique {Ac Av Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hAc : 0 < Ac) (hAv : 0 < Av) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    ∃! E : ℝ, fermiDiracCarrierDensity Ac θ (E - Ec) + ionizedAcceptorDensity NA gA EA θ E =
      fermiDiracCarrierDensity Av θ (Ev - E) + ionizedDonorDensity ND gD ED θ E := by
  sorry

-- ==== appended: R-POOL-4 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## MR-40.3–MR-40.9 · Fermi–Dirac band carriers (degenerate statistics)

For a parabolic band the carrier density at Fermi level `E` and thermal energy `θ` is
`n = N_c (2/√π) F_{1/2}((E − E_c)/θ)` with the complete Fermi–Dirac integral
`F_{1/2}(η) = ∫₀^∞ √x/(1 + e^{x−η}) dx`, and likewise `p = N_v (2/√π) F_{1/2}((E_v − E)/θ)`.
This section proves that `F_{1/2}` is finite, continuous and strictly increasing, with
`F_{1/2}(η) → 0` as `η → −∞` and `F_{1/2}(η) → ∞` as `η → ∞`, that it lies below its
Boltzmann limit `(√π/2) e^η` (so `n` is below the nondegenerate density of MR-12), and that
charge neutrality `n + N_A⁻ = p + N_D⁺` with these degenerate carriers and the partially
ionized dopants above has exactly one solution. Version: parabolic bands enter through the
`F_{1/2}` form of the carrier density (the substitution `x = (E' − E_c)/θ` in
`∫ g_c(E') f(E') dE'` with `g_c ∝ √(E' − E_c)` is not formalized). -/

/-- Complete Fermi–Dirac integral of order 1/2, `F_{1/2}(η) = ∫₀^∞ √x/(1 + e^{x−η}) dx`. -/
noncomputable def fermiDiracHalf (η : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.sqrt x / (1 + Real.exp (x - η))

/-- Fermi–Dirac electron density of a parabolic conduction band,
`n = N_c (2/√π) F_{1/2}((E − E_c)/θ)`. -/
noncomputable def fdElectronDensity (Nc Ec E θ : ℝ) : ℝ :=
  Nc * (2 / Real.sqrt Real.pi) * fermiDiracHalf ((E - Ec) / θ)

/-- Fermi–Dirac hole density of a parabolic valence band,
`p = N_v (2/√π) F_{1/2}((E_v − E)/θ)`. -/
noncomputable def fdHoleDensity (Nv Ev E θ : ℝ) : ℝ :=
  Nv * (2 / Real.sqrt Real.pi) * fermiDiracHalf ((Ev - E) / θ)

/-- **Strict monotonicity (MR-40.3).** `F_{1/2}` is strictly increasing. -/
theorem fermiDiracHalf_strictMono : StrictMono fermiDiracHalf := by
  sorry

/-- **Continuity (MR-40.4).** `F_{1/2}` is continuous (dominated convergence). -/
theorem fermiDiracHalf_continuous : Continuous fermiDiracHalf := by
  sorry

/-- **Boltzmann bound (MR-40.5).** `0 ≤ F_{1/2}(η) ≤ (√π/2) e^η`. -/
theorem fermiDiracHalf_le_boltzmann (η : ℝ) :
    0 ≤ fermiDiracHalf η ∧ fermiDiracHalf η ≤ Real.sqrt Real.pi / 2 * Real.exp η := by
  sorry

/-- **Nondegenerate limit (MR-40.6).** `F_{1/2}(η) → 0` as `η → −∞`. -/
theorem fermiDiracHalf_tendsto_atBot :
    Filter.Tendsto fermiDiracHalf Filter.atBot (nhds 0) := by
  sorry

/-- **Degenerate limit (MR-40.7).** `F_{1/2}(η) → ∞` as `η → ∞`. -/
theorem fermiDiracHalf_tendsto_atTop :
    Filter.Tendsto fermiDiracHalf Filter.atTop Filter.atTop := by
  sorry

/-- **Degenerate electrons stay below the Boltzmann density (MR-40.8).** For `N_c ≥ 0`, `θ ≠ 0`,
the Fermi–Dirac density is at most the nondegenerate density of MR-12. -/
theorem fdElectronDensity_le_electronDensity {Nc Ec E θ : ℝ} (hNc : 0 ≤ Nc) :
    fdElectronDensity Nc Ec E θ ≤ electronDensity Nc Ec E θ := by
  sorry

/-- **Charge neutrality with Fermi–Dirac carriers (MR-40.9).** With degenerate (Fermi–Dirac)
band carriers and partially ionized donors and acceptors, exactly one Fermi level satisfies
`n + N_A⁻ = p + N_D⁺`. -/
theorem fd_charge_neutrality_fermi_level_existsUnique {Nc Nv Ec Ev ND NA ED EA gD gA θ : ℝ}
    (hNc : 0 < Nc) (hNv : 0 < Nv) (hθ : 0 < θ) (hND : 0 ≤ ND) (hNA : 0 ≤ NA)
    (hgD : 0 < gD) (hgA : 0 < gA) :
    ∃! E : ℝ, fdElectronDensity Nc Ec E θ + ionizedAcceptorDensity NA gA EA θ E =
      fdHoleDensity Nv Ev E θ + ionizedDonorDensity ND gD ED θ E := by
  sorry

end Coelestis.MaterialsResponse
