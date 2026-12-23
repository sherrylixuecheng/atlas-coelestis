import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Ideal Bose gas in an isotropic harmonic trap: critical temperature and condensate fraction

Setting. Noninteracting bosons in an isotropic three-dimensional harmonic trap of angular
frequency `ω`, treated semiclassically. Energies are measured from the single-particle ground
state. Three physical inputs enter as definitions or named hypotheses:

* the trap quantum `ħω` is positive (`hOmega : 0 < hbarOmega`);
* the thermal energy `k_B T` is positive (`hT : 0 < kT`); every temperature appears through
  `kT = k_B T`, so the ratio `kT / kT_c` equals `T / T_c`;
* the particle number `N` is positive (`hN : 0 < N`).

The semiclassical density of states `g(ε) = ε² / (2 (ħω)³)` is the definition
`harmonicTrapDOS` (an assumption of the model, not derived from the discrete spectrum here).
At and below the transition the chemical potential is pinned at the ground-state energy,
`μ = 0`, so the occupation is `1 / (exp(ε / kT) − 1)` (`boseOccupationZeroMu`). The number of
thermally excited particles is `N_ex(T) = ∫₀^∞ g(ε) / (exp(ε / kT) − 1) dε`
(`trapExcitedNumber`), and the condensate number is *defined* as `N₀ := N − N_ex(T)`
(`trapCondensateNumber`).

`ζ(3)` is the real series `zetaThree = Σ_{n ≥ 0} 1/n³` (Lean's `1/0 = 0` makes the `n = 0`
term vanish, so this is `Σ_{n ≥ 1} 1/n³`); `zetaThree_eq_riemannZeta` identifies it with the
real part of Mathlib's `riemannZeta 3`.

Results.
1. `integral_boseKernel`: `∫₀^∞ t² / (eᵗ − 1) dt = 2 ζ(3)`; the integral converges
   (`integrableOn_boseKernel`).
2. `trapExcitedNumber_eq`: `N_ex(T) = ζ(3) (kT / ħω)³`.
3. `trapCriticalKT` is `ħω (N / ζ(3))^(1/3)`; `trapExcitedNumber_criticalKT` shows
   `N_ex(T_c) = N`, and `trapCriticalKT_unique` shows it is the only positive solution.
4. `trapCondensateFraction_eq`: for `T ≤ T_c`, `N₀ / N = 1 − (T / T_c)³`, and
   `trapCondensateNumber_nonneg`: `N₀ ≥ 0` there.

The hypothesis `T ≤ T_c` in item 4 is algebraically unused in the fraction identity, but it is
physically essential: above `T_c` the chemical potential is negative, `μ = 0` no longer
holds, and `N − N_ex` computed at `μ = 0` is negative rather than a condensate number.

Proof sketch. For `t > 0`, `t² / (eᵗ − 1) = Σ_{n ≥ 1} t² e^{−n t}` (geometric series); each term
integrates to `2 / n³`, using `integral_term` and `integrable_term` of the vendored Stoodfast
`PhononIntegrals` module (`∫₀^∞ t^p · n e^{−n t} dt = p!/n^p`), and the series of integrals of
norms is summable, so integral and sum commute (`integral_tsum_of_summable_integral_norm`). The
substitution `ε = kT · t` (`integral_comp_mul_left_Ioi'`) turns `N_ex` into
`(kT)³ / (2 (ħω)³) · 2 ζ(3)`. The critical temperature and the fraction are then algebra with the
real cube root `x ↦ x^(1/3)`.

Not covered: the derivation of the semiclassical density of states from the discrete trap
spectrum (or its validity condition `kT ≫ ħω`), finite-`N` and zero-point shifts of `T_c`,
interactions (Gross–Pitaevskii, AM-27), anisotropic traps, the behaviour above `T_c`
(`μ < 0`), and the uniform-box case with `ζ(3/2)`.

Sources: V. Bagnato, D. E. Pritchard and D. Kleppner, Phys. Rev. A 35, 4354 (1987),
DOI 10.1103/PhysRevA.35.4354; F. Dalfovo, S. Giorgini, L. P. Pitaevskii and S. Stringari,
Rev. Mod. Phys. 71, 463 (1999), DOI 10.1103/RevModPhys.71.463. Equation locators not checked.

Catalogue id: SM-41. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.StatMech

open MeasureTheory Set

/-- Semiclassical density of states of an isotropic 3D harmonic trap, `g(ε) = ε² / (2 (ħω)³)`. -/
noncomputable def harmonicTrapDOS (hbarOmega ε : ℝ) : ℝ := ε ^ 2 / (2 * hbarOmega ^ 3)

/-- Bose–Einstein occupation at chemical potential `μ = 0`: `1 / (exp(ε / kT) − 1)`. -/
noncomputable def boseOccupationZeroMu (kT ε : ℝ) : ℝ := 1 / (Real.exp (ε / kT) - 1)

/-- Number of thermally excited bosons, `N_ex(T) = ∫₀^∞ g(ε) / (exp(ε / kT) − 1) dε`. -/
noncomputable def trapExcitedNumber (hbarOmega kT : ℝ) : ℝ :=
  ∫ ε in Ioi (0 : ℝ), harmonicTrapDOS hbarOmega ε * boseOccupationZeroMu kT ε

/-- `ζ(3)` as the real series `Σ 1/n³` (the `n = 0` term is `0`). -/
noncomputable def zetaThree : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 3

/-- Critical thermal energy `k_B T_c = ħω (N / ζ(3))^(1/3)`. -/
noncomputable def trapCriticalKT (hbarOmega N : ℝ) : ℝ :=
  hbarOmega * (N / zetaThree) ^ (1 / 3 : ℝ)

/-- Condensate number, defined as `N₀ := N − N_ex(T)`. -/
noncomputable def trapCondensateNumber (hbarOmega kT N : ℝ) : ℝ :=
  N - trapExcitedNumber hbarOmega kT

/-! ## `ζ(3)` -/

/-- The series `Σ 1/n³` is the real part of Mathlib's `riemannZeta 3`. -/
theorem zetaThree_eq_riemannZeta : zetaThree = (riemannZeta 3).re := by
  sorry

/-- `ζ(3) > 0`. -/
theorem zetaThree_pos : 0 < zetaThree := by
  sorry

/-! ## The Bose integral `∫₀^∞ t² / (eᵗ − 1) dt = 2 ζ(3)` -/

/-- **The Bose integral**: `∫₀^∞ t² / (eᵗ − 1) dt = 2 ζ(3)`. -/
theorem integral_boseKernel :
    ∫ t in Ioi (0 : ℝ), t ^ 2 / (Real.exp t - 1) = 2 * zetaThree := by
  sorry

/-- The Bose integral converges (its value `2 ζ(3)` is not the `0` of a divergent integral). -/
theorem integrableOn_boseKernel :
    IntegrableOn (fun t : ℝ => t ^ 2 / (Real.exp t - 1)) (Ioi 0) := by
  sorry

/-! ## Excited number, critical temperature, condensate fraction -/

/-- **Thermal population of the trap**: `N_ex(T) = ζ(3) (kT / ħω)³`. -/
theorem trapExcitedNumber_eq (hbarOmega kT : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT) :
    trapExcitedNumber hbarOmega kT = zetaThree * (kT / hbarOmega) ^ 3 := by
  sorry

/-- `k_B T_c > 0`. -/
theorem trapCriticalKT_pos (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    0 < trapCriticalKT hbarOmega N := by
  sorry

/-- `(k_B T_c / ħω)³ = N / ζ(3)`. -/
theorem trapCriticalKT_div_pow_three (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    (trapCriticalKT hbarOmega N / hbarOmega) ^ 3 = N / zetaThree := by
  sorry

/-- **Critical temperature**: at `k_B T_c = ħω (N / ζ(3))^(1/3)` the thermal population equals
`N`. -/
theorem trapExcitedNumber_criticalKT (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    trapExcitedNumber hbarOmega (trapCriticalKT hbarOmega N) = N := by
  sorry

/-- `T_c` is the only positive temperature with `N_ex(T) = N`. -/
theorem trapCriticalKT_unique (hbarOmega kT N : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT)
    (hEq : trapExcitedNumber hbarOmega kT = N) : kT = trapCriticalKT hbarOmega N := by
  sorry

/-- **Condensate fraction**: for `0 < T ≤ T_c`, `N₀ / N = 1 − (T / T_c)³`. -/
theorem trapCondensateFraction_eq (hbarOmega kT N : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT)
    (hN : 0 < N) (hBelow : kT ≤ trapCriticalKT hbarOmega N) :
    trapCondensateNumber hbarOmega kT N / N = 1 - (kT / trapCriticalKT hbarOmega N) ^ 3 := by
  sorry

/-- Below `T_c` the condensate number `N₀ = N − N_ex(T)` is nonnegative. -/
theorem trapCondensateNumber_nonneg (hbarOmega kT N : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT)
    (hN : 0 < N) (hBelow : kT ≤ trapCriticalKT hbarOmega N) :
    0 ≤ trapCondensateNumber hbarOmega kT N := by
  sorry

end Coelestis.StatMech
