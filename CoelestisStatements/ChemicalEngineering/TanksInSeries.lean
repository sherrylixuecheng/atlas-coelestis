import CoelestisStatements.ChemicalEngineering.Micromixing
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Residence-time distribution of `N` equal CSTRs in series (CE-08 extension)

**Theory.** A tracer pulse enters the first of `N` equal, perfectly mixed tanks in series, each
with residence time `τ/N` (total mean residence time `τ`). With tank outlet concentrations scaled
by `q/m` (flow rate over injected amount), the tank balances are

  `c₁' = −(N/τ) c₁`, `c₁(0) = N/τ`;  `c_{k+1}' = (N/τ)(c_k − c_{k+1})`, `c_{k+1}(0) = 0`,

and they are solved by `c_{k+1}(t) = (N/τ)^{k+1} t^k e^{−Nt/τ}/k!`. The outlet of the last tank
is the Erlang (tanks-in-series) residence-time density

  `E(t) = (N/τ)^N t^{N−1} e^{−Nt/τ}/(N−1)!`,

with `∫₀^∞ E = 1`, mean `∫₀^∞ t E = τ` and variance `∫₀^∞ (t − τ)² E = τ²/N`. For `N = 1` it is
the exponential RTD of CE-08 (hazard `1/τ`).

**Setting and assumptions.** Equal tank volumes, constant volumetric flow and density, no
reaction, ideal (Dirac) pulse represented by the initial condition of tank 1. `N ≥ 1` (`hN`) and
`0 < τ` (`hTau`) for the moments; the ODE identities hold for all real `t`, `τ` and `N`.

**Version.** Equal-tank cascade; time origin at the pulse.

**Not covered.** Uniqueness of the ODE solution, unequal tanks, the fractional `N` fit to
measured variance, and the limit `N → ∞` (plug flow).

**Proof sketch.** Product rule and `(k+1)! = (k+1) k!` for the ODEs; the moments are Gamma
integrals `∫₀^∞ tⁿ e^{−bt} dt = n!/b^{n+1}`; the variance expands into the first three moments.

Catalogue: extension of CE-08 (exponential RTD). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set
open scoped Nat

namespace Coelestis.ChemicalEngineering

/-- Scaled outlet concentration of tank `k + 1` of an `N`-tank cascade with total mean residence
time `τ` after a unit pulse into tank 1: `(N/τ)^{k+1} t^k e^{−(N/τ)t}/k!`. -/
noncomputable def tankOutlet (N : ℕ) (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (N / τ) ^ (k + 1) * t ^ k * Real.exp (-(N / τ) * t) / k !

/-- Residence-time density of `N` equal tanks in series: the outlet of the last tank. -/
noncomputable def tanksInSeriesRTD (N : ℕ) (τ : ℝ) (t : ℝ) : ℝ := tankOutlet N τ (N - 1) t

/-- **First tank.** `c₁' = −(N/τ) c₁` with `c₁(0) = N/τ`. -/
theorem tankOutlet_first (N : ℕ) (τ t : ℝ) :
    HasDerivAt (tankOutlet N τ 0) (-(N / τ) * tankOutlet N τ 0 t) t ∧
      tankOutlet N τ 0 0 = N / τ := by
  sorry

/-- **Cascade.** `c_{k+1}' = (N/τ)(c_k − c_{k+1})` with `c_{k+1}(0) = 0`. -/
theorem tankOutlet_succ (N : ℕ) (τ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (tankOutlet N τ (k + 1))
        ((N / τ) * (tankOutlet N τ k t - tankOutlet N τ (k + 1) t)) t ∧
      tankOutlet N τ (k + 1) 0 = 0 := by
  sorry

/-- **Erlang RTD moments.** For `N ≥ 1` and `τ > 0` the tanks-in-series density integrates to
one, has mean `τ` and variance `τ²/N`. -/
theorem tanksInSeriesRTD_moments {N : ℕ} {τ : ℝ} (hN : 1 ≤ N) (hTau : 0 < τ) :
    ∫ t in Ioi (0 : ℝ), tanksInSeriesRTD N τ t = 1 ∧
      ∫ t in Ioi (0 : ℝ), t * tanksInSeriesRTD N τ t = τ ∧
      ∫ t in Ioi (0 : ℝ), (t - τ) ^ 2 * tanksInSeriesRTD N τ t = τ ^ 2 / N := by
  sorry

end Coelestis.ChemicalEngineering
