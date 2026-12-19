import Coelestis.SoftMatter.SquareSAWRefinement
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A ratio criterion for square-lattice walk scaling (PS-04)

The positive lattice counts are those of FormalChem. After removing the log
connective constant and `(11/32)/(k+1)` from each consecutive log ratio, the
remaining partial sums telescope to the logarithm of the normalized count
plus an explicit harmonic correction. Mathlib's Euler–Mascheroni limit gives
the equivalence, and its p-series test gives a sufficient decay bound. The
convergence or decay estimate for the actual walk ratios remains a hypothesis.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology BigOperators

namespace Coelestis.SoftMatter

/-- The log-ratio remainder for the transition from length `k + 1` to `k + 2`. -/
noncomputable def logRatioRemainder (a : ℕ → ℝ) (μ α : ℝ) (k : ℕ) : ℝ :=
  Real.log (a (k + 1 + 1) / a (k + 1)) - Real.log μ - α / ((k : ℝ) + 1)

private theorem log_ratio_partial_sum {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 < a (n + 1))
    (μ α : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, logRatioRemainder a μ α k) =
      Real.log (a (n + 1)) - Real.log (a 1) - (n : ℝ) * Real.log μ - α * (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, logRatioRemainder,
      Real.log_div (ha (n + 1)).ne' (ha n).ne']
    simp only [Nat.succ_eq_add_one, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring

/-- Ordinary convergence of the signed remainders is equivalent to positive-amplitude scaling. -/
theorem positive_scaling_iff_log_ratio_partial_sums {a : ℕ → ℝ} {μ α : ℝ}
    (ha : ∀ n : ℕ, 0 < a (n + 1)) (hμ : 0 < μ) :
    (∃ A : ℝ, 0 < A ∧
      Tendsto (fun n : ℕ => a n / (μ ^ n * (n : ℝ) ^ α)) atTop (𝓝 A)) ↔
    (∃ S : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, logRatioRemainder a μ α k)
      atTop (𝓝 S)) := by
  let normalized (n : ℕ) : ℝ := a n / (μ ^ n * (n : ℝ) ^ α)
  let remainderSum (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, logRatioRemainder a μ α k
  let correction (n : ℕ) : ℝ :=
    (Real.log (a 1) - Real.log μ) + α * ((harmonic n : ℝ) - Real.log ((n : ℝ) + 1))
  let K : ℝ := (Real.log (a 1) - Real.log μ) + α * Real.eulerMascheroniConstant
  have hcorrection : Tendsto correction atTop (𝓝 K) := by
    simpa only [correction, K, Nat.cast_add, Nat.cast_one] using
      (Real.tendsto_harmonic_sub_log_add_one.const_mul α).const_add
        (Real.log (a 1) - Real.log μ)
  have hnorm_pos (n : ℕ) : 0 < normalized (n + 1) := by
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (ha n) (mul_pos (pow_pos hμ _) (Real.rpow_pos_of_pos hn _))
  have hidentity (n : ℕ) : remainderSum n + correction n = Real.log (normalized (n + 1)) := by
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow : 0 < μ ^ (n + 1) := pow_pos hμ _
    have hrpow : 0 < ((n + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hn _
    dsimp only [remainderSum, correction, normalized]
    rw [log_ratio_partial_sum ha, Real.log_div (ha n).ne' (mul_pos hpow hrpow).ne',
      Real.log_mul hpow.ne' hrpow.ne', Real.log_pow, Real.log_rpow hn]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  change (∃ A : ℝ, 0 < A ∧ Tendsto normalized atTop (𝓝 A)) ↔
    (∃ S : ℝ, Tendsto remainderSum atTop (𝓝 S))
  constructor
  · rintro ⟨A, hA, hlim⟩
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr hlim
    refine ⟨Real.log A - K, ((hshift.log hA.ne').sub hcorrection).congr fun n => ?_⟩
    change Real.log (normalized (n + 1)) - correction n = remainderSum n
    rw [← hidentity n]
    ring
  · rintro ⟨S, hS⟩
    have hlog : Tendsto (fun n : ℕ => Real.log (normalized (n + 1))) atTop (𝓝 (S + K)) :=
      (hS.add hcorrection).congr hidentity
    refine ⟨Real.exp (S + K), Real.exp_pos _, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    exact hlog.rexp.congr (fun n => Real.exp_log (hnorm_pos n))

/-- At the connective constant, convergence of the signed remainders is necessary and sufficient. -/
theorem square_saw_scaling_iff_log_ratio_partial_sums {μ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ)) :
    NienhuisSquareLatticeScaling ↔
    ∃ S : ℝ, Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n,
        logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32) k)
      atTop (𝓝 S) := by
  obtain ⟨b, hb, _, hbroot, _⟩ := square_saw_connective_constant
  have hbase : b = μ := tendsto_nhds_unique hbroot hroot
  have hμ : 0 < μ := by linarith
  have hcount (n : ℕ) : 0 < (sawCount (n + 1) : ℝ) := by
    have h := (pow_pos (by decide : 0 < (2 : ℕ)) (n + 1)).trans_le
      (square_saw_count_two_pow_le (n + 1))
    exact_mod_cast h
  exact (square_saw_scaling_iff_at_connective_constant hroot).trans
    (positive_scaling_iff_log_ratio_partial_sums hcount hμ)

/-- Absolute summability of the corrected log ratios suffices for the conjectured scaling. -/
theorem square_saw_scaling_of_log_ratio_summable {μ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ))
    (hrem : Summable (logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32))) :
    NienhuisSquareLatticeScaling :=
  (square_saw_scaling_iff_log_ratio_partial_sums hroot).mpr ⟨_, hrem.hasSum.tendsto_sum_nat⟩

/-- An eventual bound by a power of order −1−δ suffices for the conjectured scaling. -/
theorem square_saw_scaling_of_log_ratio_power_bound {μ C δ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ))
    (hδ : 0 < δ)
    (hbound : ∀ᶠ k : ℕ in atTop,
      ‖logRatioRemainder (fun j => (sawCount j : ℝ)) μ (11 / 32) k‖ ≤
        C * ((k : ℝ) + 1) ^ (-1 - δ)) :
    NienhuisSquareLatticeScaling := by
  have hp : Summable (fun k : ℕ => (k : ℝ) ^ (-1 - δ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-1 - δ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  exact square_saw_scaling_of_log_ratio_summable hroot
    ((hshift.mul_left C).of_norm_bounded_eventually_nat hbound)

end Coelestis.SoftMatter
