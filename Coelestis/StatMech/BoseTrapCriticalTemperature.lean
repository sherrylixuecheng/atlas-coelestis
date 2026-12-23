import Stoodfast.Physics.StatMech.PhononIntegrals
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
  unfold zetaThree
  rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by norm_num)]
  have hfun : (fun n : ℕ => 1 / (n : ℂ) ^ 3) = fun n : ℕ => (((1 / (n : ℝ) ^ 3 : ℝ)) : ℂ) := by
    funext n; push_cast; ring
  rw [hfun, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- `ζ(3) > 0`. -/
theorem zetaThree_pos : 0 < zetaThree := by
  unfold zetaThree
  refine (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).tsum_pos
    (fun n => by positivity) 1 (by norm_num)

/-! ## The Bose integral `∫₀^∞ t² / (eᵗ − 1) dt = 2 ζ(3)` -/

/-- `t² / (eᵗ − 1) = Σ_{n ≥ 0} t² e^{−(n+1) t}` for `t > 0`. -/
private lemma hasSum_boseKernel {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => t ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
      (t ^ 2 / (Real.exp t - 1)) := by
  have hr0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (t ^ 2 * Real.exp (-t))
  convert h using 1
  · funext n
    rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · have hpos : 0 < Real.exp t := Real.exp_pos t
    rw [Real.exp_neg]
    have h1 : (1 : ℝ) - (Real.exp t)⁻¹ = (Real.exp t)⁻¹ * (Real.exp t - 1) := by
      rw [mul_sub, inv_mul_cancel₀ hpos.ne', mul_one]
    rw [h1, mul_inv, inv_inv, div_eq_mul_inv, mul_assoc (t ^ 2), ← mul_assoc (Real.exp t)⁻¹,
      inv_mul_cancel₀ hpos.ne', one_mul]

/-- Rewrite one series term in the form used by Stoodfast's `integral_term`. -/
private lemma boseTerm_eq (n : ℕ) :
    (fun t : ℝ => t ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * t))) =
      fun t : ℝ => (((n + 1 : ℕ) : ℝ))⁻¹ *
        (t ^ 2 * (((n + 1 : ℕ) : ℝ) * Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))) := by
  have hm : (((n + 1 : ℕ) : ℝ)) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'
  funext t
  rw [mul_left_comm (t ^ 2), inv_mul_cancel_left₀ hm]

private lemma integrable_boseTerm (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * t))) (Ioi 0) := by
  rw [boseTerm_eq n]
  exact (Stoodfast.Physics.StatMech.PhononIntegrals.integrable_term 2 (n + 1)).const_mul _

/-- `∫₀^∞ t² e^{−m t} dt = 2 / m³` for `m = n + 1`. -/
private lemma integral_boseTerm (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) =
      2 * (1 / (((n + 1 : ℕ) : ℝ)) ^ 3) := by
  rw [boseTerm_eq n, integral_const_mul,
    Stoodfast.Physics.StatMech.PhononIntegrals.integral_term 2 (by norm_num) (n + 1),
    show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]]
  ring

/-- **The Bose integral**: `∫₀^∞ t² / (eᵗ − 1) dt = 2 ζ(3)`. -/
theorem integral_boseKernel :
    ∫ t in Ioi (0 : ℝ), t ^ 2 / (Real.exp t - 1) = 2 * zetaThree := by
  have heq : ∫ t in Ioi (0 : ℝ), t ^ 2 / (Real.exp t - 1) =
      ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, t ^ 2 * Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => (hasSum_boseKernel ht).tsum_eq.symm
  rw [heq, ← integral_tsum_of_summable_integral_norm]
  · simp only [integral_boseTerm]
    rw [tsum_mul_left]
    congr 1
    unfold zetaThree
    rw [(Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).tsum_eq_zero_add]
    simp
  · exact fun n => integrable_boseTerm n
  · have hs : Summable fun n : ℕ => (2 : ℝ) * (1 / (((n + 1 : ℕ) : ℝ)) ^ 3) :=
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num))).mul_left 2
    refine hs.congr fun n => ?_
    rw [← integral_boseTerm n]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg]
    positivity

/-- The Bose integral converges (its value `2 ζ(3)` is not the `0` of a divergent integral). -/
theorem integrableOn_boseKernel :
    IntegrableOn (fun t : ℝ => t ^ 2 / (Real.exp t - 1)) (Ioi 0) := by
  by_contra hNot
  have h0 := MeasureTheory.integral_undef hNot
  rw [integral_boseKernel] at h0
  linarith [zetaThree_pos]

/-! ## Excited number, critical temperature, condensate fraction -/

/-- **Thermal population of the trap**: `N_ex(T) = ζ(3) (kT / ħω)³`. -/
theorem trapExcitedNumber_eq (hbarOmega kT : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT) :
    trapExcitedNumber hbarOmega kT = zetaThree * (kT / hbarOmega) ^ 3 := by
  have hcv : kT * ∫ t in Ioi (0 : ℝ),
        harmonicTrapDOS hbarOmega (kT * t) * boseOccupationZeroMu kT (kT * t) =
      ∫ ε in Ioi (0 : ℝ), harmonicTrapDOS hbarOmega ε * boseOccupationZeroMu kT ε := by
    have h := integral_comp_mul_left_Ioi'
      (fun ε => harmonicTrapDOS hbarOmega ε * boseOccupationZeroMu kT ε) 0 hT
    rw [mul_zero, smul_eq_mul] at h
    exact h
  have hpt : ∀ t : ℝ,
      harmonicTrapDOS hbarOmega (kT * t) * boseOccupationZeroMu kT (kT * t) =
        kT ^ 2 / (2 * hbarOmega ^ 3) * (t ^ 2 / (Real.exp t - 1)) := by
    intro t
    unfold harmonicTrapDOS boseOccupationZeroMu
    rw [mul_div_cancel_left₀ t hT.ne']
    ring
  have hint : ∫ t in Ioi (0 : ℝ),
        harmonicTrapDOS hbarOmega (kT * t) * boseOccupationZeroMu kT (kT * t) =
      ∫ t in Ioi (0 : ℝ), kT ^ 2 / (2 * hbarOmega ^ 3) * (t ^ 2 / (Real.exp t - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => hpt t
  unfold trapExcitedNumber
  rw [← hcv, hint, integral_const_mul, integral_boseKernel]
  ring

/-- Real cube root followed by the cube. -/
private lemma cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  have h := Real.rpow_inv_natCast_pow hx (n := 3) (by norm_num)
  rwa [show ((3 : ℕ) : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] at h

/-- `k_B T_c > 0`. -/
theorem trapCriticalKT_pos (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    0 < trapCriticalKT hbarOmega N :=
  mul_pos hOmega (Real.rpow_pos_of_pos (div_pos hN zetaThree_pos) _)

/-- `(k_B T_c / ħω)³ = N / ζ(3)`. -/
theorem trapCriticalKT_div_pow_three (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    (trapCriticalKT hbarOmega N / hbarOmega) ^ 3 = N / zetaThree := by
  unfold trapCriticalKT
  rw [mul_div_cancel_left₀ _ hOmega.ne']
  exact cbrt_cube (div_nonneg hN.le zetaThree_pos.le)

/-- **Critical temperature**: at `k_B T_c = ħω (N / ζ(3))^(1/3)` the thermal population equals
`N`. -/
theorem trapExcitedNumber_criticalKT (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    trapExcitedNumber hbarOmega (trapCriticalKT hbarOmega N) = N := by
  rw [trapExcitedNumber_eq _ _ hOmega (trapCriticalKT_pos hbarOmega N hOmega hN),
    trapCriticalKT_div_pow_three hbarOmega N hOmega hN]
  exact mul_div_cancel₀ N zetaThree_pos.ne'

/-- `T_c` is the only positive temperature with `N_ex(T) = N`. -/
theorem trapCriticalKT_unique (hbarOmega kT N : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT)
    (hEq : trapExcitedNumber hbarOmega kT = N) : kT = trapCriticalKT hbarOmega N := by
  rw [trapExcitedNumber_eq _ _ hOmega hT] at hEq
  have hq : N / zetaThree = (kT / hbarOmega) ^ 3 := by
    rw [← hEq, mul_div_cancel_left₀ _ zetaThree_pos.ne']
  unfold trapCriticalKT
  rw [hq, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (div_nonneg hT.le hOmega.le) (by norm_num : (3 : ℕ) ≠ 0),
    mul_div_cancel₀ _ hOmega.ne']

/-- **Condensate fraction**: for `0 < T ≤ T_c`, `N₀ / N = 1 − (T / T_c)³`. -/
theorem trapCondensateFraction_eq (hbarOmega kT N : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT)
    (hN : 0 < N) (hBelow : kT ≤ trapCriticalKT hbarOmega N) :
    trapCondensateNumber hbarOmega kT N / N = 1 - (kT / trapCriticalKT hbarOmega N) ^ 3 := by
  have hratio : (kT / trapCriticalKT hbarOmega N) ^ 3 =
      (kT / hbarOmega) ^ 3 / (trapCriticalKT hbarOmega N / hbarOmega) ^ 3 := by
    rw [← div_pow, div_div_div_cancel_right₀ hOmega.ne']
  unfold trapCondensateNumber
  rw [hratio, trapCriticalKT_div_pow_three hbarOmega N hOmega hN,
    trapExcitedNumber_eq hbarOmega kT hOmega hT, div_div_eq_mul_div, sub_div,
    div_self hN.ne']
  ring

/-- Below `T_c` the condensate number `N₀ = N − N_ex(T)` is nonnegative. -/
theorem trapCondensateNumber_nonneg (hbarOmega kT N : ℝ) (hOmega : 0 < hbarOmega) (hT : 0 < kT)
    (hN : 0 < N) (hBelow : kT ≤ trapCriticalKT hbarOmega N) :
    0 ≤ trapCondensateNumber hbarOmega kT N := by
  have hTc := trapCriticalKT_pos hbarOmega N hOmega hN
  have hr1 : (kT / trapCriticalKT hbarOmega N) ^ 3 ≤ 1 :=
    pow_le_one₀ (div_nonneg hT.le hTc.le) ((div_le_one₀ hTc).2 hBelow)
  have hq : 0 ≤ trapCondensateNumber hbarOmega kT N / N := by
    rw [trapCondensateFraction_eq hbarOmega kT N hOmega hT hN hBelow]
    linarith
  have h := mul_nonneg hq hN.le
  rwa [div_mul_cancel₀ _ hN.ne'] at h

end Coelestis.StatMech
