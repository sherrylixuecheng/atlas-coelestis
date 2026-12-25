import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Coelestis.VibrationRotation.FranckCondon
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Kasha's rule and the weak-coupling energy-gap law (SP-10)

Fix one spin multiplicity and two electronically excited states. From the higher state,
constant competing rates `kRad` and `kIC` lead to emission or irreversible internal
conversion to the lowest state. The latter emits with probability `yieldLow`. Conditional on
an emitted photon, the common total-rate denominator cancels from both first-event weights.
The higher-state photon fraction is then at most `ε / (1 + ε)` when `kRad ≤ ε * (yieldLow * kIC)`.
This model excludes repopulation and intersystem crossing pathways that feed either state.

The second model assumes the low-temperature, weak-displacement, large-gap saddle-point
approximation of Englman–Jortner (1970), Eq. (5.7). In units `x = ΔE / (ℏ ωM)`, let
`S = d εM / (ℏ ωM)` be the total Huang–Rhys factor of the accepting modes of maximum
frequency. The gap-independent constant `A` absorbs the electronic coupling and fixed
frequency factors. The model rate is `A exp(-x (log (x/S) - 1)) / √x`. The logarithm grows
strictly with the gap, giving strict decrease on `exp(1) * S ≤ x` at fixed `A` and `S`.
This proves a property of the saddle-point expression. Its derivation, approximation error,
strong-displacement regime, and conical intersections are outside this model.
-/

namespace Coelestis.Spectroscopy

/-- The conditional higher-state photon fraction in the irreversible two-state scheme. -/
noncomputable def higherStatePhotonFraction (kRad kIC yieldLow : ℝ) : ℝ :=
  kRad / (kRad + yieldLow * kIC)

/-- The lowest state's fluorescence yield enters the Kasha rate-competition criterion. -/
theorem kasha_higherStatePhotonFraction_le {kRad kIC yieldLow ε : ℝ}
    (hRad : 0 ≤ kRad) (hIC : 0 < kIC) (hYield : 0 < yieldLow) (_hYieldLe : yieldLow ≤ 1)
    (hε : 0 ≤ ε) (hFast : kRad ≤ ε * (yieldLow * kIC)) :
    higherStatePhotonFraction kRad kIC yieldLow ≤ ε / (1 + ε) := by
  have hLow : 0 < yieldLow * kIC := mul_pos hYield hIC
  rw [higherStatePhotonFraction, div_le_div_iff₀ (add_pos_of_nonneg_of_pos hRad hLow)
    (by linarith : 0 < 1 + ε)]
  nlinarith

/-- Englman–Jortner Eq. (5.7) in gap units of the highest accepting vibrational quantum. -/
noncomputable def weakCouplingGapRate (A S x : ℝ) : ℝ :=
  A * Real.exp (-(x * (Real.log (x / S) - 1))) / Real.sqrt x

/-- At fixed accepting-mode displacement and prefactor, the model rate strictly decreases
with the gap in the region where the logarithmic suppression coefficient is nonnegative. -/
theorem weakCouplingGapRate_lt {A S x y : ℝ} (hA : 0 < A) (hS : 0 < S)
    (hLarge : Real.exp 1 * S ≤ x) (hGap : x < y) :
    weakCouplingGapRate A S y < weakCouplingGapRate A S x := by
  have hx : 0 < x := (mul_pos (Real.exp_pos 1) hS).trans_le hLarge
  have hy : 0 < y := hx.trans hGap
  have hLogX : 0 ≤ Real.log (x / S) - 1 := by
    rw [sub_nonneg, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hS).2 hLarge)
  have hLog : Real.log (x / S) - 1 < Real.log (y / S) - 1 :=
    sub_lt_sub_right (Real.log_lt_log (div_pos hx hS) (div_lt_div_of_pos_right hGap hS)) 1
  have hExponent : x * (Real.log (x / S) - 1) < y * (Real.log (y / S) - 1) :=
    (mul_le_mul_of_nonneg_right hGap.le hLogX).trans_lt (mul_lt_mul_of_pos_left hLog hy)
  have hNumerator := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hExponent)) hA
  unfold weakCouplingGapRate
  calc
    _ ≤ A * Real.exp (-(y * (Real.log (y / S) - 1))) / Real.sqrt x :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hx) (Real.sqrt_le_sqrt hGap.le)
    _ < _ := div_lt_div_of_pos_right hNumerator (Real.sqrt_pos.2 hx)

end Coelestis.Spectroscopy

/-!
## SP-10 · Energy-gap law from Poisson Franck–Condon factors (single accepting mode, `T = 0`)

**Theory.** The energy-gap law for nonradiative decay (Englman and Jortner, 1970): in the weak
coupling limit the rate falls off roughly like `exp(−N (log(N/S) − 1))` with the gap `N`
measured in accepting-mode quanta and Huang–Rhys factor `S`.

**What changes against SP-10.2.** There the saddle-point rate expression
`weakCouplingGapRate` is a definition, and only its monotonicity is proved. Here the rate is
built from the vibronic overlaps instead. Model: one accepting harmonic mode of equal frequency
in both electronic states, displaced by `d` (VR-08), zero temperature, the Condon approximation,
and the golden rule with energy conservation, so the rate for a gap of `N` quanta is
`C · |⟨N|0⟩|²` (`franckCondonGapRate`), where the prefactor `C ≥ 0` collects the electronic
coupling and density factors. The overlaps are the Poisson factors `e^{−S} Sᴺ/N!` with
`S = d²/2`, *derived* in VR-08 (`fcFactor_eq_poisson`).

Derived here:
* the rate strictly decreases with each extra quantum of gap once `N + 1 > S`;
* `|⟨N|0⟩|² ≤ e^{−S} (e S / N)ᴺ` from `N! ≥ (N/e)ᴺ`;
* hence the rate is at most `C e^{−S} exp(−N (log(N/S) − 1))`, the Englman–Jortner exponent.

Not covered: several accepting modes, frequency changes, finite temperature, the `1/√N`
prefactor of the saddle-point formula (here only an upper bound), and non-integer gaps.

Catalogue id: SP-10 (uses VR-08). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

open Coelestis.VibrationRotation

/-- Zero-temperature golden-rule rate for a gap of `N` quanta of a single displaced accepting
mode: prefactor `C` times the Franck–Condon factor `|⟨N|0⟩|²`. -/
noncomputable def franckCondonGapRate (C d : ℝ) (N : ℕ) : ℝ := C * fcFactor d N

/-- **Energy-gap law, monotone form.** Past the Poisson maximum (`S < N + 1`) one more quantum
of gap strictly lowers the rate. -/
theorem franckCondonGapRate_succ_lt {C d : ℝ} {N : ℕ} (hC : 0 < C) (hd : d ≠ 0)
    (hGap : huangRhys d < (N : ℝ) + 1) :
    franckCondonGapRate C d (N + 1) < franckCondonGapRate C d N := by
  have hS : 0 < huangRhys d := by
    unfold huangRhys
    have hSq : 0 < d ^ 2 := by positivity
    linarith
  unfold franckCondonGapRate
  rw [fcFactor_eq_poisson, fcFactor_eq_poisson]
  refine mul_lt_mul_of_pos_left ?_ hC
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hEq : Real.exp (-huangRhys d) * huangRhys d ^ (N + 1) / ((N + 1).factorial : ℝ) =
      (Real.exp (-huangRhys d) * huangRhys d ^ N / N.factorial) *
        (huangRhys d / ((N : ℝ) + 1)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hEq]
  exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hN1).2 hGap)

/-- **Large-gap bound on the Franck–Condon factor.** `|⟨N|0⟩|² ≤ e^{−S} (e S / N)ᴺ`. -/
theorem fcFactor_le_gapBound (d : ℝ) {N : ℕ} (hN : 0 < N) :
    fcFactor d N ≤ Real.exp (-huangRhys d) * (Real.exp 1 * huangRhys d / N) ^ N := by
  rw [fcFactor_eq_poisson, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hS0 : 0 ≤ huangRhys d := by
    unfold huangRhys
    positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNN : (0 : ℝ) < (N : ℝ) ^ N := pow_pos hNpos N
  have hFact : (0 : ℝ) < N.factorial := by positivity
  have hExp := Real.pow_div_factorial_le_exp (x := (N : ℝ)) hNpos.le N
  have hKey : (N : ℝ) ^ N ≤ Real.exp N * N.factorial := (div_le_iff₀ hFact).1 hExp
  rw [div_pow, mul_pow, Real.exp_one_pow, div_le_div_iff₀ hFact hNN]
  calc
    huangRhys d ^ N * (N : ℝ) ^ N ≤ huangRhys d ^ N * (Real.exp N * N.factorial) :=
      mul_le_mul_of_nonneg_left hKey (pow_nonneg hS0 N)
    _ = Real.exp N * huangRhys d ^ N * N.factorial := by ring

/-- **Energy-gap law, exponential form.** The golden-rule rate is bounded by the
Englman–Jortner exponent: `k_N ≤ C e^{−S} exp(−N (log(N/S) − 1))`. -/
theorem franckCondonGapRate_le_englmanJortner {C d : ℝ} {N : ℕ} (hC : 0 ≤ C) (hd : d ≠ 0)
    (hN : 0 < N) :
    franckCondonGapRate C d N ≤
      C * Real.exp (-huangRhys d) *
        Real.exp (-((N : ℝ) * (Real.log ((N : ℝ) / huangRhys d) - 1))) := by
  have hS : 0 < huangRhys d := by
    unfold huangRhys
    have hSq : 0 < d ^ 2 := by positivity
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hBase : 0 < Real.exp 1 * huangRhys d / N := by positivity
  have hPow : (Real.exp 1 * huangRhys d / N) ^ N =
      Real.exp (-((N : ℝ) * (Real.log ((N : ℝ) / huangRhys d) - 1))) := by
    rw [← Real.exp_log (pow_pos hBase N), Real.log_pow,
      Real.log_div (mul_pos (Real.exp_pos 1) hS).ne' hNpos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hS.ne', Real.log_exp,
      Real.log_div hNpos.ne' hS.ne']
    congr 1
    ring
  unfold franckCondonGapRate
  rw [← hPow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (fcFactor_le_gapBound d hN) hC

end Coelestis.Spectroscopy

/-!
## SP-10 · The `1/√N` prefactor: Englman–Jortner asymptotics from Stirling's formula

In the same single-mode model, the golden-rule rate `C e^{−S} Sᴺ/N!` divided by the
Englman–Jortner Eq. (5.7) expression `weakCouplingGapRate A S N` with `A = C e^{−S}/√(2π)` is
exactly `√(2π N) (N/e)ᴺ / N!` (`franckCondonGapRate_div_weakCouplingGapRate`), which tends to `1`
by Stirling's formula (`franckCondonGapRate_tendsto_weakCouplingGapRate`). So the assumed
saddle-point rate of SP-10.2, prefactor included, is the large-gap asymptotic form of the derived
Franck–Condon rate. Not covered: several accepting modes and finite temperature. Added by Claude
Opus 5.5 medium (SP-10.5, SP-10.6).
-/

namespace Coelestis.Spectroscopy

open Coelestis.VibrationRotation Filter Topology

/-- **Exact ratio to the Englman–Jortner expression.** For `N ≥ 1`, the Franck–Condon rate
divided by `weakCouplingGapRate (C e^{−S}/√(2π)) S N` is `√(2π N) (N/e)ᴺ / N!`. -/
theorem franckCondonGapRate_div_weakCouplingGapRate {C d : ℝ} {N : ℕ} (hC : C ≠ 0)
    (hd : d ≠ 0) (hN : 0 < N) :
    franckCondonGapRate C d N /
        weakCouplingGapRate (C * Real.exp (-huangRhys d) / Real.sqrt (2 * Real.pi))
          (huangRhys d) N =
      Real.sqrt (2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N / N.factorial := by
  have hS : 0 < huangRhys d := by
    unfold huangRhys
    have hSq : 0 < d ^ 2 := by positivity
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hBase : 0 < Real.exp 1 * huangRhys d / N := by positivity
  have hPow : Real.exp (-((N : ℝ) * (Real.log ((N : ℝ) / huangRhys d) - 1))) =
      (Real.exp 1 * huangRhys d / N) ^ N := by
    rw [← Real.exp_log (pow_pos hBase N), Real.log_pow,
      Real.log_div (mul_pos (Real.exp_pos 1) hS).ne' hNpos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hS.ne', Real.log_exp,
      Real.log_div hNpos.ne' hS.ne']
    congr 1
    ring
  have hFact : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hES : 0 < Real.exp (-huangRhys d) := Real.exp_pos _
  have e1 : Real.sqrt (2 * Real.pi * N) = Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt N := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have e2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  have hSne : huangRhys d ≠ 0 := hS.ne'
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hEne : Real.exp 1 ≠ 0 := hE.ne'
  have hESne : Real.exp (-huangRhys d) ≠ 0 := hES.ne'
  have hFne : (N.factorial : ℝ) ≠ 0 := hFact.ne'
  have hpine : Real.sqrt Real.pi ≠ 0 := hpi.ne'
  have h2ne : Real.sqrt 2 ≠ 0 := h2.ne'
  have hsNne : Real.sqrt N ≠ 0 := hsN.ne'
  unfold franckCondonGapRate weakCouplingGapRate
  rw [fcFactor_eq_poisson, hPow, e1, e2]
  simp only [div_pow, mul_pow]
  field_simp

/-- **Englman–Jortner asymptotics.** As the gap `N → ∞`, the Franck–Condon rate is asymptotic
to the Englman–Jortner expression `weakCouplingGapRate (C e^{−S}/√(2π)) S N`, `1/√N`
prefactor included: their ratio tends to `1`. -/
theorem franckCondonGapRate_tendsto_weakCouplingGapRate {C d : ℝ} (hC : C ≠ 0) (hd : d ≠ 0) :
    Tendsto (fun N : ℕ => franckCondonGapRate C d N /
        weakCouplingGapRate (C * Real.exp (-huangRhys d) / Real.sqrt (2 * Real.pi))
          (huangRhys d) N) atTop (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hlim : Tendsto (fun N : ℕ => Real.sqrt Real.pi / Stirling.stirlingSeq N) atTop
      (𝓝 (Real.sqrt Real.pi / Real.sqrt Real.pi)) :=
    tendsto_const_nhds.div Stirling.tendsto_stirlingSeq_sqrt_pi hpi
  rw [div_self hpi] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [franckCondonGapRate_div_weakCouplingGapRate hC hd hN, Stirling.stirlingSeq]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hFact : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have h2N : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.2 (by positivity)
  have hNe : 0 < ((N : ℝ) / Real.exp 1) ^ N := by positivity
  rw [show (2 * Real.pi * N : ℝ) = Real.pi * (2 * N) by ring,
    Real.sqrt_mul Real.pi_pos.le]
  field_simp

end Coelestis.Spectroscopy
