import Coelestis.QuantumFieldTheory.SchwingerProductLimit

/-!
# Tests for the Schwinger finite-product limit (QF-25 supplement)

**Known answers.** Two bins with multiplicities `2, 3` and occupations `1/2, 3/4` give the
persistence product `(1/2)² (1/4)³ = 1/256`; `spinorVacuumProduct_rate` then splits its
normalized negative log over the bins: `−log(1/256)/5 = (2/5) log 2 + (3/5) log 4`.

**Witness for the limit theorem** (`b = m = 1`). The density sequence is constant, equal to
the target `f(p) = (2b/(2π)³)(−log(1 − e^{−π(m² + |p|²)/b}))`. It is integrable because its
integral is the positive Schwinger series (an integral of a non-integrable function would be
`0`). One bin per stage carries occupation `1 − e^{−∫f}`, so its normalized log rate equals
`∫ f` exactly. Every hypothesis then holds, and the theorem gives the Schwinger rate.
-/

open Filter MeasureTheory
open scoped BigOperators Topology
open Coelestis.QuantumFieldTheory

namespace Coelestis.QuantumFieldTheory.SchwingerProductLimitTest

private noncomputable def occ2 (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 3 / 4

/-- **Known answer.** The two-bin persistence product. -/
example : spinorVacuumProduct ({0, 1} : Finset ℕ) (fun i => i + 2) occ2 = 1 / 256 := by
  norm_num [spinorVacuumProduct, occ2]

/-- **Witness and known answer.** The bin decomposition of the two-bin log rate. -/
example : -Real.log (1 / 256) / 5 = 2 / 5 * Real.log 2 + 3 / 5 * Real.log 4 := by
  have h := spinorVacuumProduct_rate ({0, 1} : Finset ℕ) (fun i => i + 2) occ2 5
    (by intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num [occ2])
  rw [show spinorVacuumProduct ({0, 1} : Finset ℕ) (fun i => i + 2) occ2 = 1 / 256 by
    norm_num [spinorVacuumProduct, occ2]] at h
  rw [h, Finset.sum_pair (by norm_num)]
  norm_num [occ2]
  rw [one_div, one_div, Real.log_inv, Real.log_inv]
  ring

/-- The Schwinger log density at `b = m = 1`. -/
private noncomputable def fS (p : ℝ × ℝ) : ℝ :=
  (2 * 1 / (2 * Real.pi) ^ 3) * (-Real.log (1 - schwingerModeOccupation 1 1 p.1 p.2))

private lemma series_pos :
    0 < ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * Real.pi * 1 ^ 2 / 1) / (n + 1 : ℝ) ^ 2 := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine Summable.tsum_pos (hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_))
    (fun n => by positivity) 0 (by positivity)
  have hle : Real.exp (-(n + 1 : ℝ) * Real.pi * 1 ^ 2 / 1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ ((n : ℝ) + 1) * Real.pi := by positivity
    linarith
  gcongr

private lemma int_log :
    Integrable (fun p : ℝ × ℝ => -Real.log (1 - schwingerModeOccupation 1 1 p.1 p.2)) := by
  by_contra h
  have hser := schwinger_vacuum_decay_series 1 1 one_pos one_pos
  rw [integral_undef h, mul_zero] at hser
  have : 0 < (1 : ℝ) ^ 2 / (4 * Real.pi ^ 3) *
      ∑' n : ℕ, Real.exp (-(n + 1 : ℝ) * Real.pi * 1 ^ 2 / 1) / (n + 1 : ℝ) ^ 2 :=
    mul_pos (by positivity) series_pos
  linarith

private lemma int_fS : Integrable fS := int_log.const_mul _

/-- Occupation of the single bin, chosen so that its log rate is `∫ f`. -/
private noncomputable def occ1 : ℝ := 1 - Real.exp (-∫ p, fS p)

/-- **Witness.** All hypotheses of `spinorVacuumProduct_rate_tendsto` hold, and the
normalized log persistence tends to the Schwinger rate. -/
example : Tendsto (fun _ : ℕ => -Real.log (spinorVacuumProduct ({0} : Finset ℕ)
      (fun _ => 1) (fun _ => occ1)) / 1) atTop
      (𝓝 ((1 : ℝ) ^ 2 / (4 * Real.pi ^ 3) * ∑' k : ℕ,
        Real.exp (-(k + 1 : ℝ) * Real.pi * 1 ^ 2 / 1) / (k + 1 : ℝ) ^ 2)) :=
  spinorVacuumProduct_rate_tendsto (fun _ => {0}) (fun _ _ => 1) (fun _ _ => occ1)
    (fun _ => 1) (fun _ => fS) (fun p => ‖fS p‖) 1 1 one_pos one_pos
    (by intro n i _; simp only [occ1]; linarith [Real.exp_pos (-∫ p, fS p)])
    (fun _ => int_fS.aestronglyMeasurable) int_fS.norm
    (fun _ => Eventually.of_forall fun _ => le_rfl)
    (by intro n; simp [occ1, Real.log_exp])
    (Eventually.of_forall fun _ => tendsto_const_nhds)

end Coelestis.QuantumFieldTheory.SchwingerProductLimitTest
