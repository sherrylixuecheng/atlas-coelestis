import Coelestis.AdvancedQuantum.RobinLevinson
import Mathlib.Tactic.LinearCombination

/-!
# Multichannel Robin phase count with repeated boundary eigenvalues (QA-07 supplement)

For a free multichannel half-line, express a constant Hermitian boundary
coupling in an orthonormal eigenbasis. The total reflection phase is the
sum of its channel phases. The exponential boundary conditions select the
channels at the given decay rate, allowing arbitrary amplitudes there.
Consequently repeated eigenvalues contribute their full multiplicity, while
zero boundary eigenvalues supply the threshold correction. This result
uses the supplied eigenchannel coordinates. General short-range interactions
and the spectral realization on the half-line remain open.
-/

open Filter
open scoped Topology BigOperators

namespace Coelestis.AdvancedQuantum

set_option autoImplicit false


/-- A vector exponential meets the boundary condition precisely when its
nonzero amplitudes are in the boundary eigenspace of its decay rate. -/
theorem robin_multichannel_decay_support {n : ℕ} (a v : Fin n → ℝ) (κ : ℝ) (hκ : 0 < κ) :
    (∀ i, deriv (fun x => v i * robinDecayMode κ x) 0 = -a i * v i) ↔
      ∀ i, v i ≠ 0 → κ ∈ robinDecayRates (a i) := by
  have hDeriv : HasDerivAt (robinDecayMode κ) (-κ) 0 := by
    change HasDerivAt (fun x => Real.exp (-κ * x)) (-κ) 0
    simpa only [id_eq, mul_one, mul_zero, Real.exp_zero, one_mul] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-κ)).exp
  have hAmp (i : Fin n) : deriv (fun x => v i * robinDecayMode κ x) 0 = v i * -κ :=
    (hDeriv.const_mul (v i)).deriv
  have hRate (i : Fin n) : κ ∈ robinDecayRates (a i) ↔ κ = a i := by
    classical
    simp [robinDecayRates, hκ]
  simp_rw [hAmp, hRate]
  constructor
  · intro h i hi
    have hz : v i * (a i - κ) = 0 := by linear_combination h i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)).symm
  · intro h i
    by_cases hi : v i = 0
    · simp [hi]
    · rw [h i hi]
      ring

/-- The total channel phase at zero is the positive-eigenvalue count, with
multiplicity, corrected by half the number of nonzero boundary eigenvalues. -/
theorem robin_multichannel_levinson {n : ℕ} (a : Fin n → ℝ) :
    let positive : Finset (Fin n) := Finset.univ.filter (fun i => 0 < a i)
    let nonzero : Finset (Fin n) := Finset.univ.filter (fun i => a i ≠ 0)
    Tendsto (fun k => ∑ i, robinPhase (a i) k) atTop (𝓝 0) ∧
    Tendsto (fun k => ∑ i, robinPhase (a i) k) (𝓝[>] 0)
      (𝓝 (((positive.card : ℝ) - (nonzero.card : ℝ) / 2) * Real.pi)) := by
  classical
  constructor
  · simpa using tendsto_finsetSum (Finset.univ : Finset (Fin n))
      (fun i _ => (robin_levinson_phase_count (a i)).1)
  · have h := tendsto_finsetSum (Finset.univ : Finset (Fin n))
      (fun i _ => (robin_levinson_phase_count (a i)).2.1)
    have hPos (i : Fin n) : ((robinDecayRates (a i)).card : ℝ) =
        if 0 < a i then 1 else 0 := by
      by_cases hi : 0 < a i <;> simp [robinDecayRates, Finset.filter_singleton, hi]
    have hNonzero (i : Fin n) : (if a i = 0 then 0 else (1 : ℝ) / 2) =
        (if a i ≠ 0 then 1 else 0) / 2 := by
      by_cases hi : a i = 0 <;> simp [hi]
    have hCount (P : Fin n → Prop) [DecidablePred P] :
        (∑ i : Fin n, if P i then (1 : ℝ) else 0) =
          ((Finset.univ.filter P).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    have hHalf : (∑ i : Fin n, ((if a i ≠ 0 then 1 else 0) : ℝ) / 2) =
        ((Finset.univ.filter (fun i => a i ≠ 0)).card : ℝ) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hCount]
    simp_rw [hPos, hNonzero, ← Finset.sum_mul, Finset.sum_sub_distrib, hCount, hHalf] at h
    exact h
end Coelestis.AdvancedQuantum
