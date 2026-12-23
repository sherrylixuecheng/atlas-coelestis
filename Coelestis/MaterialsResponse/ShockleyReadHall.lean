import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# MR-23 · Shockley–Read–Hall recombination through a single trap level (proof)

Proofs of the statements in `CoelestisStatements/MaterialsResponse/ShockleyReadHall.lean`, under
the same names. Catalogue id MR-23.

**Proof sketch.**
* Detailed balance: multiplying `c_n n₀ N_t (1 − f₀) = e_n N_t f₀` by
  `e_p N_t (1 − f₀) = c_p p₀ N_t f₀` gives `e_n e_p = c_n c_p n₀ p₀` after cancelling
  `N_t² f₀ (1 − f₀) ≠ 0`; then use `n₀ p₀ = n_i²`.
* Steady state: net electron capture minus net hole capture equals
  `N_t ((c_n n + c_p p₁) − f (c_n (n + n₁) + c_p (p + p₁)))`, which vanishes exactly at the
  stated `f` because `N_t > 0` and the bracket is affine in `f` with positive slope.
* Rate: with `U` the common net rate, `τ_n U = n (1 − f) − n₁ f` and `τ_p U = p f − p₁ (1 − f)`
  (using `τ_n c_n N_t = 1`, `τ_p c_p N_t = 1`); the combination
  `(n + n₁) τ_p U + (p + p₁) τ_n U` has its `f` terms cancel and equals `n p − n₁ p₁`.
* Sign: the denominator `τ_p (n + n₁) + τ_n (p + p₁)` is positive.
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
  unfold electronCapture electronEmission at hBalanceN
  unfold holeCapture holeEmission at hBalanceP
  have hOneSub : (1 : ℝ) - f0 ≠ 0 := by
    intro h
    linarith
  have hprod : (en * ep) * (Nt ^ 2 * f0 * (1 - f0)) =
      (ni ^ 2 * (cn * cp)) * (Nt ^ 2 * f0 * (1 - f0)) := by
    linear_combination (-(ep * Nt * (1 - f0))) * hBalanceN - (cn * n0 * Nt * (1 - f0)) * hBalanceP
      + (cn * cp * Nt ^ 2 * f0 * (1 - f0)) * hMassAction
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hcn.ne' hcp.ne')]
  exact mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hNt.ne') hf0Pos.ne') hOneSub) hprod

/-- **Steady state.** With emission coefficients `e_n = c_n n₁`, `e_p = c_p p₁`, the net
electron and net hole capture rates are equal exactly when the occupancy is
`f = (c_n n + c_p p₁)/(c_n (n + n₁) + c_p (p + p₁))`. -/
theorem steadyState_iff {cn cp Nt n p n1 p1 : ℝ} (hcn : 0 < cn) (hcp : 0 < cp) (hNt : 0 < Nt)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (f : ℝ) :
    netElectronCapture cn (cn * n1) Nt n f = netHoleCapture cp (cp * p1) Nt p f ↔
      f = trapOccupancy cn cp n p n1 p1 := by
  have hD : 0 < cn * (n + n1) + cp * (p + p1) := by
    have hA := mul_pos hcn (add_pos_of_nonneg_of_pos hn hn1)
    have hB := mul_pos hcp (add_pos_of_nonneg_of_pos hp hp1)
    linarith
  have key : netElectronCapture cn (cn * n1) Nt n f - netHoleCapture cp (cp * p1) Nt p f =
      Nt * ((cn * n + cp * p1) - f * (cn * (n + n1) + cp * (p + p1))) := by
    unfold netElectronCapture netHoleCapture electronCapture electronEmission holeCapture
      holeEmission
    ring
  rw [trapOccupancy, eq_div_iff hD.ne']
  constructor
  · intro h
    have h0 := key
    rw [h, sub_self] at h0
    rcases mul_eq_zero.mp h0.symm with hN | hX
    · exact absurd hN hNt.ne'
    · linarith
  · intro h
    rw [← sub_eq_zero, key, h, sub_self, mul_zero]

/-- **The steady-state occupancy is a proper fraction.** For positive capture coefficients,
`n, p ≥ 0` and `n₁, p₁ > 0`, the steady-state occupancy lies strictly between 0 and 1. -/
theorem trapOccupancy_mem_Ioo {cn cp n p n1 p1 : ℝ} (hcn : 0 < cn) (hcp : 0 < cp)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) :
    0 < trapOccupancy cn cp n p n1 p1 ∧ trapOccupancy cn cp n p n1 p1 < 1 := by
  have hD : 0 < cn * (n + n1) + cp * (p + p1) := by
    have hA := mul_pos hcn (add_pos_of_nonneg_of_pos hn hn1)
    have hB := mul_pos hcp (add_pos_of_nonneg_of_pos hp hp1)
    linarith
  have hNum : 0 < cn * n + cp * p1 := by
    have hA := mul_nonneg hcn.le hn
    have hB := mul_pos hcp hp1
    linarith
  have hGap : cn * n + cp * p1 < cn * (n + n1) + cp * (p + p1) := by
    have hA := mul_pos hcn hn1
    have hB := mul_nonneg hcp.le hp
    nlinarith
  unfold trapOccupancy
  exact ⟨div_pos hNum hD, (div_lt_one hD).mpr hGap⟩

/-- The SRH denominator `τ_p (n + n₁) + τ_n (p + p₁)` is positive for positive lifetimes,
`n, p ≥ 0` and `n₁, p₁ > 0`. -/
theorem srhDenominator_pos {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) :
    0 < tauP * (n + n1) + tauN * (p + p1) := by
  have hA := mul_pos hTauP (add_pos_of_nonneg_of_pos hn hn1)
  have hB := mul_pos hTauN (add_pos_of_nonneg_of_pos hp hp1)
  linarith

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
  have hSS := (steadyState_iff hcn hcp hNt hn hp hn1 hp1
    (trapOccupancy cn cp n p n1 p1)).mpr rfl
  have hD := srhDenominator_pos (one_div_pos.mpr (mul_pos hcn hNt))
    (one_div_pos.mpr (mul_pos hcp hNt)) hn hp hn1 hp1
  have hTauN : 1 / (cn * Nt) * (cn * Nt) = 1 := one_div_mul_cancel (mul_ne_zero hcn.ne' hNt.ne')
  have hTauP : 1 / (cp * Nt) * (cp * Nt) = 1 := one_div_mul_cancel (mul_ne_zero hcp.ne' hNt.ne')
  have hE : netElectronCapture cn (cn * n1) Nt n (trapOccupancy cn cp n p n1 p1) =
      srhRate n p ni n1 p1 (1 / (cn * Nt)) (1 / (cp * Nt)) := by
    rw [srhRate, eq_div_iff hD.ne', ← hTrapProduct]
    generalize trapOccupancy cn cp n p n1 p1 = f at hSS ⊢
    simp only [netElectronCapture, netHoleCapture, electronCapture, electronEmission,
      holeCapture, holeEmission] at hSS ⊢
    linear_combination (1 / (cp * Nt) * (n + n1)) * hSS
      + ((n + n1) * (p * f - p1 + p1 * f)) * hTauP
      + ((p + p1) * (n - n * f - n1 * f)) * hTauN
  exact ⟨hE, hSS.symm.trans hE⟩

/-- **No net recombination in equilibrium.** `U = 0` exactly when `n p = n_i²`. -/
theorem srhRate_eq_zero_iff {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (ni : ℝ) :
    srhRate n p ni n1 p1 tauN tauP = 0 ↔ n * p = ni ^ 2 := by
  rw [srhRate, div_eq_zero_iff,
    or_iff_left (srhDenominator_pos hTauN hTauP hn hp hn1 hp1).ne', sub_eq_zero]

/-- **Net recombination under excess carriers.** `U > 0` exactly when `n p > n_i²`. -/
theorem srhRate_pos_iff {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (ni : ℝ) :
    0 < srhRate n p ni n1 p1 tauN tauP ↔ ni ^ 2 < n * p := by
  rw [srhRate, div_pos_iff_of_pos_right (srhDenominator_pos hTauN hTauP hn hp hn1 hp1),
    sub_pos]

/-- **Net generation under carrier depletion.** `U < 0` exactly when `n p < n_i²`. -/
theorem srhRate_neg_iff {n p n1 p1 tauN tauP : ℝ} (hTauN : 0 < tauN) (hTauP : 0 < tauP)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hn1 : 0 < n1) (hp1 : 0 < p1) (ni : ℝ) :
    srhRate n p ni n1 p1 tauN tauP < 0 ↔ n * p < ni ^ 2 := by
  rw [srhRate, div_lt_iff₀ (srhDenominator_pos hTauN hTauP hn hp hn1 hp1), zero_mul, sub_neg]

end Coelestis.MaterialsResponse
