import Coelestis.SoftMatter.TubeCoinPathExit
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# First exit on a fixed tube with independent random holding times (PS-11)

The absorbing fair-coin walk is the one in PS-81. An independent infinite
product supplies nonnegative holding times with a common probability law.
The nth holding time is spent before the nth toss, counting from zero. The
physical clock is the supremum of the durations accumulated along the
capped paths, so it includes the wait for the absorbing step. Independent
product marginals give the mean accumulated duration at a fixed coin
path and horizon. Tonelli and monotone convergence remove the cap.
A finite holding mean yields an integrable real exit clock. The holding
law is prescribed, without a microscopic derivation or a renewal model.

Catalogue parent: PS-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators ENNReal

namespace Coelestis.SoftMatter

/-- The joint law of fair tosses and independent identically distributed holds. -/
noncomputable def tubeCoinClockMeasure (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    Measure ((ℕ → Bool) × (ℕ → ℝ≥0∞)) :=
  tubeCoinPathMeasure.prod (Measure.infinitePi (fun _ : ℕ ↦ ν))

/-- Accumulated holding time through absorption, with the supremum of capped
durations used on paths that exhaust every horizon. -/
noncomputable def tubeCoinPhysicalExit (m i : ℕ) (state : (ℕ → Bool) × (ℕ → ℝ≥0∞)) :
    ℝ≥0∞ :=
  ⨆ n : ℕ, ∑ k ∈ Finset.range (tubeCoinCappedExit m i (fun j : Fin n ↦ state.1 j.val)),
    state.2 k

private theorem tubeClockPrefix_measurable (n : ℕ) :
    Measurable (fun path : ℕ → Bool ↦ fun k : Fin n ↦ path k.val) :=
  measurable_pi_iff.mpr (fun k ↦ measurable_pi_apply k.val)

private theorem tubeClockPrefix_le_succ (m : ℕ) (n i : ℕ) (path : ℕ → Bool) :
    tubeCoinCappedExit m i (fun k : Fin n ↦ path k.val) ≤
      tubeCoinCappedExit m i (fun k : Fin (n + 1) ↦ path k.val) := by
  induction n generalizing i path with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    by_cases hi : 0 < i ∧ i < m
    · simp only [tubeCoinCappedExit, ite_eq_left hi]
      exact Nat.add_le_add_left (ih _ (fun k ↦ path (k + 1))) _
    · simp [tubeCoinCappedExit, hi]

private theorem tubeClockFiniteSum_measurable (n : ℕ) :
    Measurable (fun holds : ℕ → ℝ≥0∞ ↦ ∑ k ∈ Finset.range n, holds k) :=
  Finset.measurable_fun_sum _ (fun k _ ↦ measurable_pi_apply k)

private theorem tubeCoinPhysicalExit_measurable (m i : ℕ) :
    Measurable (tubeCoinPhysicalExit m i) := by
  apply Measurable.iSup
  intro n
  let cap (path : ℕ → Bool) : ℕ :=
    tubeCoinCappedExit m i (fun k : Fin n ↦ path k.val)
  have hCap : Measurable cap :=
    (measurable_of_countable _).comp (tubeClockPrefix_measurable n)
  have hSum : Measurable (fun z : ℕ × (ℕ → ℝ≥0∞) ↦ ∑ k ∈ Finset.range z.1, z.2 k) :=
    measurable_from_prod_countable_right tubeClockFiniteSum_measurable
  exact hSum.comp ((hCap.comp measurable_fst).prodMk measurable_snd)

/-- The extended mean physical duration is the mean step count times the
mean of one holding time. -/
theorem tube_coin_physical_exit_lintegral (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    (∫⁻ state, tubeCoinPhysicalExit m i state ∂tubeCoinClockMeasure ν) =
      ENNReal.ofReal ((i : ℝ) * ((m : ℝ) - i)) * ∫⁻ t, t ∂ν := by
  let ρ : Measure (ℕ → ℝ≥0∞) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let τ : ℝ≥0∞ := ∫⁻ t, t ∂ν
  let _ : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  have hCoordinate (k : ℕ) : (∫⁻ holds, holds k ∂ρ) = τ := by
    calc
      _ = ∫⁻ t, t ∂(Measure.map (fun holds : ℕ → ℝ≥0∞ ↦ holds k) ρ) :=
        (lintegral_map (f := id) measurable_id (measurable_pi_apply k)).symm
      _ = τ := by rw [show Measure.map (fun holds : ℕ → ℝ≥0∞ ↦ holds k) ρ = ν
        from Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k]
  have hInner (path : ℕ → Bool) :
      (∫⁻ holds, tubeCoinPhysicalExit m i (path, holds) ∂ρ) = tubeCoinExit m i path * τ := by
    let cap (n : ℕ) := tubeCoinCappedExit m i (fun k : Fin n ↦ path k.val)
    have hMono : Monotone (fun n (holds : ℕ → ℝ≥0∞) ↦ ∑ k ∈ Finset.range (cap n), holds k) :=
      monotone_nat_of_le_succ fun n holds ↦
        Finset.sum_le_sum_of_subset
          (Finset.range_subset_range.mpr (tubeClockPrefix_le_succ m n i path))
    unfold tubeCoinPhysicalExit tubeCoinExit
    change (∫⁻ holds, ⨆ n : ℕ, ∑ k ∈ Finset.range (cap n), holds k ∂ρ) =
      (⨆ n : ℕ, (cap n : ℝ≥0∞)) * τ
    rw [lintegral_iSup (fun n ↦ tubeClockFiniteSum_measurable (cap n)) hMono, ENNReal.iSup_mul]
    congr with n
    rw [lintegral_finsetSum _ (fun k _ ↦ measurable_pi_apply k)]
    simp [hCoordinate, Finset.sum_const, nsmul_eq_mul]
  have hExit : Measurable (tubeCoinExit m i) := by
    refine Measurable.iSup fun n ↦ ?_
    exact (measurable_of_countable fun path : Fin n → Bool ↦
      (tubeCoinCappedExit m i path : ℝ≥0∞)).comp (tubeClockPrefix_measurable n)
  change (∫⁻ z, tubeCoinPhysicalExit m i z ∂tubeCoinPathMeasure.prod ρ) =
    ENNReal.ofReal ((i : ℝ) * ((m : ℝ) - i)) * τ
  rw [lintegral_prod _ (tubeCoinPhysicalExit_measurable m i).aemeasurable]
  simp_rw [hInner]
  rw [lintegral_mul_const _ hExit, tube_coin_exit_lintegral m hm i hi]

/-- Finite mean holds give an almost surely finite, integrable exit clock
whose real mean is the one-hold mean times i(m−i). -/
theorem tube_coin_physical_exit_integral (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    (hν : (∫⁻ t, t ∂ν) ≠ ∞) (m i : ℕ) (hm : 0 < m) (hi : i ≤ m) :
    (∀ᵐ state ∂tubeCoinClockMeasure ν, tubeCoinPhysicalExit m i state < ∞) ∧
    Integrable (fun state ↦ (tubeCoinPhysicalExit m i state).toReal) (tubeCoinClockMeasure ν) ∧
    (∫ state, (tubeCoinPhysicalExit m i state).toReal ∂tubeCoinClockMeasure ν) =
      ((i : ℝ) * ((m : ℝ) - i)) * (∫⁻ t, t ∂ν).toReal := by
  have hMean := tube_coin_physical_exit_lintegral ν m i hm hi
  have hFinite : (∫⁻ state, tubeCoinPhysicalExit m i state ∂tubeCoinClockMeasure ν) ≠ ∞ := by
    rw [hMean]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν
  have hMeas := (tubeCoinPhysicalExit_measurable m i).aemeasurable
        (μ := tubeCoinClockMeasure ν)
  have hAE := ae_lt_top' hMeas hFinite
  refine ⟨hAE, integrable_toReal_of_lintegral_ne_top hMeas hFinite, ?_⟩
  rw [integral_toReal hMeas hAE, hMean, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  exact mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr (Nat.cast_le.mpr hi))

end Coelestis.SoftMatter
