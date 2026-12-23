import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# MR-23 · Shockley–Read–Hall recombination through a single trap level (statement)

**Theory.** Recombination of electrons and holes through a single kind of trap (deep level) in the
gap of a non-degenerate semiconductor (Shockley and Read 1952; Hall 1952). A trap of density
`N_t` is occupied by an electron with probability `f`. Four processes change its occupancy:
electron capture `c_n n N_t (1 − f)`, electron emission `e_n N_t f`, hole capture `c_p p N_t f`
and hole emission `e_p N_t (1 − f)`. In steady state the trap occupancy does not change, so the
net electron capture rate equals the net hole capture rate; this common value is the
recombination rate
`U = (n p − n_i²) / (τ_p (n + n₁) + τ_n (p + p₁))`, with `τ_n = 1/(c_n N_t)`,
`τ_p = 1/(c_p N_t)`.

**Setting and assumptions.** All quantities are real numbers in consistent units; the four rates
are definitions. Hypotheses, stated where used: capture coefficients `c_n, c_p > 0`, trap density
`N_t > 0`, carrier densities `n, p ≥ 0`, and `n₁, p₁ > 0`.
* `emission_detailedBalance`: the emission coefficients are fixed by detailed balance. In an
  equilibrium state with densities `n₀ p₀ = n_i²` (the law of mass action, MR-12, taken here as a
  hypothesis) and occupancy `0 < f₀ < 1`, electron capture balances electron emission and hole
  capture balances hole emission; then `n₁ := e_n / c_n` and `p₁ := e_p / c_p` satisfy
  `n₁ p₁ = n_i²`. The later theorems therefore take `e_n = c_n n₁`, `e_p = c_p p₁` and the
  hypothesis `n₁ p₁ = n_i²`. The identification `n₁ = N_c e^{−(E_c − E_t)/kT}` with the trap
  level `E_t` (which needs the Fermi–Dirac occupancy of the trap and the Boltzmann densities of
  MR-12) is not stated; detailed balance is assumed to hold for the same coefficients away from
  equilibrium (coefficients independent of `n`, `p`).
* `steadyState_iff`: the steady-state condition determines the occupancy uniquely,
  `f = (c_n n + c_p p₁) / (c_n (n + n₁) + c_p (p + p₁))`, and `trapOccupancy_mem_Ioo` shows
  `0 < f < 1`.
* `srh_recombination_rate`: at this occupancy both net capture rates equal `U`.
* `srhRate_eq_zero_iff`, `srhRate_pos_iff`, `srhRate_neg_iff`: `U` is zero, positive or negative
  exactly as `n p − n_i²` is (net recombination under injection, net generation under
  depletion). `srhDenominator_pos` is the positivity of the denominator used for these.

**Not covered here.** Multiple trap levels or a continuum of levels, Auger and radiative
recombination, trap kinetics out of steady state, degenerate statistics, the temperature and
trap-level dependence of `n₁`, `p₁`, and the low-injection limit `U ≈ Δn/τ_n` (stated only in
words: for `p ≫ n, n₁, p₁` the formula reduces to it).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/MaterialsResponse/ShockleyReadHall.lean` under the same names.
-/

namespace Coelestis.MaterialsResponse

/-- Electron capture rate `c_n n N_t (1 − f)` into the empty traps. -/
def electronCapture (cn Nt n f : ℝ) : ℝ := cn * n * Nt * (1 - f)

/-- Electron emission rate `e_n N_t f` from the occupied traps. -/
def electronEmission (en Nt f : ℝ) : ℝ := en * Nt * f

/-- Hole capture rate `c_p p N_t f` by the occupied traps. -/
def holeCapture (cp Nt p f : ℝ) : ℝ := cp * p * Nt * f

/-- Hole emission rate `e_p N_t (1 − f)` from the empty traps. -/
def holeEmission (ep Nt f : ℝ) : ℝ := ep * Nt * (1 - f)

/-- Net electron capture rate: electron capture minus electron emission. -/
def netElectronCapture (cn en Nt n f : ℝ) : ℝ :=
  electronCapture cn Nt n f - electronEmission en Nt f

/-- Net hole capture rate: hole capture minus hole emission. -/
def netHoleCapture (cp ep Nt p f : ℝ) : ℝ :=
  holeCapture cp Nt p f - holeEmission ep Nt f

/-- Steady-state trap occupancy `f = (c_n n + c_p p₁)/(c_n (n + n₁) + c_p (p + p₁))`. -/
noncomputable def trapOccupancy (cn cp n p n1 p1 : ℝ) : ℝ :=
  (cn * n + cp * p1) / (cn * (n + n1) + cp * (p + p1))

/-- Shockley–Read–Hall rate `U = (n p − n_i²)/(τ_p (n + n₁) + τ_n (p + p₁))`. -/
noncomputable def srhRate (n p ni n1 p1 tauN tauP : ℝ) : ℝ :=
  (n * p - ni ^ 2) / (tauP * (n + n1) + tauN * (p + p1))

/-- **Detailed balance fixes the emission coefficients.** If in an equilibrium state with
densities `n₀ p₀ = n_i²`, trap density `N_t > 0` and trap occupancy `0 < f₀ < 1` each capture
process balances its inverse emission process, then `n₁ = e_n / c_n` and `p₁ = e_p / c_p` satisfy
`n₁ p₁ = n_i²`. -/
theorem emission_detailedBalance {cn cp en ep Nt n0 p0 f0 ni : ℝ} (hcn : 0 < cn) (hcp : 0 < cp)
    (hNt : 0 < Nt) (hf0Pos : 0 < f0) (hf0LtOne : f0 < 1)
    (hBalanceN : electronCapture cn Nt n0 f0 = electronEmission en Nt f0)
    (hBalanceP : holeCapture cp Nt p0 f0 = holeEmission ep Nt f0)
    (hMassAction : n0 * p0 = ni ^ 2) :
    en / cn * (ep / cp) = ni ^ 2 := by
  sorry

/-- **Steady state.** With emission coefficients `e_n = c_n n₁`, `e_p = c_p p₁`, the net
electron and net hole capture rates are equal exactly when the occupancy is
`f = (c_n n + c_p p₁)/(c_n (n + n₁) + c_p (p + p₁))`. -/
theorem steadyState_iff {cn cp Nt n p n1 p1 : ℝ} (hcn : 0 < cn) (hcp : 0 < cp) (hNt : 0 < Nt)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (f : ℝ) :
    netElectronCapture cn (cn * n1) Nt n f = netHoleCapture cp (cp * p1) Nt p f ↔
      f = trapOccupancy cn cp n p n1 p1 := by
  sorry

/-- **The steady-state occupancy is a proper fraction.** For positive capture coefficients,
`n, p ≥ 0` and `n₁, p₁ > 0`, the steady-state occupancy lies strictly between 0 and 1. -/
theorem trapOccupancy_mem_Ioo {cn cp n p n1 p1 : ℝ} (hcn : 0 < cn) (hcp : 0 < cp)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) :
    0 < trapOccupancy cn cp n p n1 p1 ∧ trapOccupancy cn cp n p n1 p1 < 1 := by
  sorry

/-- The SRH denominator `τ_p (n + n₁) + τ_n (p + p₁)` is positive for positive lifetimes,
`n, p ≥ 0` and `n₁, p₁ > 0`. -/
theorem srhDenominator_pos {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) :
    0 < tauP * (n + n1) + tauN * (p + p1) := by
  sorry

/-- **Shockley–Read–Hall rate.** At the steady-state occupancy, with `n₁ p₁ = n_i²`, the net
electron capture rate and the net hole capture rate both equal
`U = (n p − n_i²)/(τ_p (n + n₁) + τ_n (p + p₁))`, where `τ_n = 1/(c_n N_t)` and
`τ_p = 1/(c_p N_t)`. -/
theorem srh_recombination_rate {cn cp Nt n p n1 p1 ni : ℝ} (hcn : 0 < cn) (hcp : 0 < cp)
    (hNt : 0 < Nt) (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1)
    (hTrapProduct : n1 * p1 = ni ^ 2) :
    netElectronCapture cn (cn * n1) Nt n (trapOccupancy cn cp n p n1 p1) =
        srhRate n p ni n1 p1 (1 / (cn * Nt)) (1 / (cp * Nt)) ∧
      netHoleCapture cp (cp * p1) Nt p (trapOccupancy cn cp n p n1 p1) =
        srhRate n p ni n1 p1 (1 / (cn * Nt)) (1 / (cp * Nt)) := by
  sorry

/-- **No net recombination in equilibrium.** `U = 0` exactly when `n p = n_i²`. -/
theorem srhRate_eq_zero_iff {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (ni : ℝ) :
    srhRate n p ni n1 p1 tauN tauP = 0 ↔ n * p = ni ^ 2 := by
  sorry

/-- **Net recombination under excess carriers.** `U > 0` exactly when `n p > n_i²`. -/
theorem srhRate_pos_iff {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (ni : ℝ) :
    0 < srhRate n p ni n1 p1 tauN tauP ↔ ni ^ 2 < n * p := by
  sorry

/-- **Net generation under carrier depletion.** `U < 0` exactly when `n p < n_i²`. -/
theorem srhRate_neg_iff {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (ni : ℝ) :
    srhRate n p ni n1 p1 tauN tauP < 0 ↔ n * p < ni ^ 2 := by
  sorry

end Coelestis.MaterialsResponse
