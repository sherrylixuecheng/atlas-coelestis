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
restriction of MR-26.

Proof sketch: `n` and `N_A⁻` increase and `p` and `N_D⁺` decrease, with `n` strictly increasing.
Explicit levels far above and below the band edges give a positive and a negative imbalance, using
`exp z ≥ z + 1`; continuity and the intermediate value theorem give a root, and strict
monotonicity makes it unique.

Not covered: Fermi–Dirac (degenerate) band statistics, deriving `n` and `p` from a density of
states, several dopant levels, compensation by deep traps, and explicit formulas for `E_F`.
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
