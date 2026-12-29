import Coelestis.SoftMatter.TubeTruncatedHorizon
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# PS-11 · First exit of a symmetric fixed-tube walk on fair coin paths

The sites run from 0 to m, with absorption at either endpoint. A coin
path selects one nearest-neighbor step per unit time. The finite capped
exit mean is obtained by separating the first toss from the remaining
tosses. Monotone convergence then gives the uncapped mean for independent
fair tosses. This fixed-tube result uses a prescribed discrete walk.
Microscopic Rouse dynamics and renewal after absorption are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Coelestis.SoftMatter

/-- The number of tosses used before absorption or exhaustion of the finite path. -/
def tubeCoinCappedExit (m : ℕ) : {n : ℕ} → ℕ → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | n + 1, i, path =>
    if 0 < i ∧ i < m then
      1 + tubeCoinCappedExit m (n := n) (if path 0 then i + 1 else i - 1) (Fin.tail path)
    else 0

/-- Independent fair tosses indexed by the nonnegative integers. -/
noncomputable def tubeCoinPathMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ =>
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)))

/-- The absorbing exit time, with infinite value when every horizon is exhausted. -/
noncomputable def tubeCoinExit (m i : ℕ) (path : ℕ → Bool) : ℝ≥0∞ :=
  ⨆ n : ℕ, (tubeCoinCappedExit m i (fun k : Fin n => path k.val) : ℝ≥0∞)

/-- The uniform mean over explicit finite coin paths agrees with the backward recursion. -/
theorem tube_coin_capped_exit_mean (m n i : ℕ) :
    (∑ path : Fin n → Bool, (tubeCoinCappedExit m i path : ℝ)) / 2 ^ n =
      tubeTruncatedMean m 1 n i := by
  induction n generalizing i with
  | zero => simp [tubeCoinCappedExit, tubeTruncatedMean]
  | succ n ih =>
    by_cases hInterior : 0 < i ∧ i < m
    · let term (path : Fin (n + 1) → Bool) : ℝ :=
        (tubeCoinCappedExit m i path : ℝ)
      have hSplit : (∑ path : Fin (n + 1) → Bool, term path) =
          ∑ pair : Bool × (Fin n → Bool), term (Fin.cons pair.1 pair.2) :=
        (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp term |>.symm
      change (∑ path : Fin (n + 1) → Bool, term path) / 2 ^ (n + 1) = _
      rw [hSplit, Fintype.sum_prod_type, Fintype.univ_bool]
      simp [term, tubeCoinCappedExit, hInterior, tubeTruncatedMean, Finset.sum_add_distrib]
      rw [← ih (i - 1), ← ih (i + 1), pow_succ]
      field_simp
      ring
    · simp [tubeCoinCappedExit, tubeTruncatedMean, hInterior]

/-- The expected exit time for the infinite fair-coin path is quadratic in the start site. -/
theorem tube_coin_exit_lintegral (m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i ≤ m) :
    (∫⁻ path, tubeCoinExit m i path ∂tubeCoinPathMeasure) =
      ENNReal.ofReal ((i : ℝ) * ((m : ℝ) - i)) := by
  let takePath (n : ℕ) (path : ℕ → Bool) (k : Fin n) : Bool := path k.val
  let capped (n : ℕ) (path : ℕ → Bool) : ℝ≥0∞ := tubeCoinCappedExit m i (takePath n path)
  have hMonotoneSteps (n : ℕ) (j : ℕ) (path : ℕ → Bool) :
      tubeCoinCappedExit m j (takePath n path) ≤ tubeCoinCappedExit m j (takePath (n + 1) path) := by
    induction n generalizing j path with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases hj : 0 < j ∧ j < m
      · simp only [tubeCoinCappedExit, ite_eq_left hj, takePath]
        exact Nat.add_le_add_left (ih _ (fun k => path (k + 1))) _
      · simp [tubeCoinCappedExit, hj]
  have hPrefix (n : ℕ) : Measurable (takePath n) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hCap (n : ℕ) : Measurable (fun b : Fin n → Bool => (tubeCoinCappedExit m i b : ℝ≥0∞)) :=
    measurable_of_countable _
  have hMeas (n : ℕ) : Measurable (capped n) := (hCap n).comp (hPrefix n)
  have hMono : Monotone capped := monotone_nat_of_le_succ fun n path => by
    change (tubeCoinCappedExit m i (takePath n path) : ℝ≥0∞) ≤
      (tubeCoinCappedExit m i (takePath (n + 1) path) : ℝ≥0∞)
    exact_mod_cast hMonotoneSteps n i path
  have hInt (n : ℕ) :
      (∫⁻ path, capped n path ∂tubeCoinPathMeasure) =
        ENNReal.ofReal (tubeTruncatedMean m 1 n i) := by
    rw [← tube_coin_capped_exit_mean m n i]
    change (∫⁻ path, (tubeCoinCappedExit m i (takePath n path) : ℝ≥0∞) ∂tubeCoinPathMeasure) = _
    rw [← lintegral_map (hCap n) (hPrefix n)]
    unfold tubeCoinPathMeasure
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun k : Fin n => k.val) Fin.val_injective,
      Measure.infinitePi_eq_pi, lintegral_fintype]
    have hFair (b : Bool) :
        bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)) {b} =
          (2 : ℝ≥0∞)⁻¹ := by
      let p : unitInterval := Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)
      have hp : (p : ℝ) = 1 / 2 := by
        change max 0 (min 1 (1 / 2 : ℝ)) = _
        norm_num
      have hpNN : unitInterval.toNNReal p = (2 : NNReal)⁻¹ := by
        apply NNReal.eq
        change (p : ℝ) = _
        norm_num [hp]
      have hsNN : unitInterval.toNNReal (unitInterval.symm p) = (2 : NNReal)⁻¹ := by
        apply NNReal.eq
        change 1 - (p : ℝ) = _
        norm_num [hp]
      change bernoulliMeasure true false p {b} = _
      cases b <;> simp [hpNN, hsNN]
    simp_rw [Measure.pi_singleton, hFair]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul,
      ← ENNReal.inv_pow]
    rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < (2 : ℝ) ^ n),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv]
  have hLimit : Tendsto (fun n => ∫⁻ path, capped n path ∂tubeCoinPathMeasure) atTop
      (𝓝 (ENNReal.ofReal ((i : ℝ) * ((m : ℝ) - i)))) := by
    simp_rw [hInt]
    simpa only [one_mul] using
      ENNReal.tendsto_ofReal (tube_truncatedMean_tendsto m hm 1 zero_le_one i hi)
  have hIntegralMono : Monotone (fun n => ∫⁻ path, capped n path ∂tubeCoinPathMeasure) :=
    fun _ _ h => lintegral_mono (hMono h)
  change (∫⁻ path, ⨆ n, capped n path ∂tubeCoinPathMeasure) = _
  rw [lintegral_iSup hMeas hMono]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hIntegralMono) hLimit

end Coelestis.SoftMatter
