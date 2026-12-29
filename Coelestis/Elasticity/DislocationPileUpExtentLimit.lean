import Coelestis.Elasticity.DislocationPileUpWeakContinuum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EA-13 · Sharp finite pile-up extent and asymptotic dimensional count

For the actual strictly ordered reciprocal-force equilibria with positive
A and τ and N=n+1 mobile sites, every normalized position is at most
4(1+1/N). The bound follows from the finite moment recurrence at all
orders. Bounded continuous tests of the continuum profile show that
the last mobile site eventually exceeds each strict lower threshold
below 4, so its normalized position tends to 4.

In the full ordering the last mobile site is Fin.last (n+1), and the
extent is its distance to the pin. The extent per mobile count tends to
2A/τ and the reciprocal count per extent tends to τ/(2A).
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The dimensional distance from the pin to the last mobile dislocation. -/
noncomputable def discretePileUpExtent {n : ℕ} (x : Fin (n + 2) → ℝ) : ℝ :=
  x (Fin.last (n + 1)) - x 0

open MeasureTheory Metric Set

private lemma normalized_extent_mono {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x) :
    StrictMono (pileUpNormalizedPosition x A τ) := by
  intro i j hij
  unfold pileUpNormalizedPosition pileUpScaledPosition
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right (hx (Fin.succ_lt_succ_iff.mpr hij)) _) (by positivity))
    (by positivity)

private lemma normalized_extent_pos {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x) (i : Fin (n + 1)) :
    0 < pileUpNormalizedPosition x A τ i := by
  unfold pileUpNormalizedPosition pileUpScaledPosition
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr (hx (Fin.succ_pos i)))) (by positivity)

private lemma extent_moment_nonneg {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x) (k : ℕ) :
    0 ≤ pileUpEmpiricalMoment x A τ k := by
  unfold pileUpEmpiricalMoment
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun i _ => pow_nonneg (normalized_extent_pos x A τ hA hτ hx i).le _

private lemma catalan_extent_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h := succ_mul_catalan_eq_centralBinom k
  rw [Nat.add_mul, one_mul] at h
  have h' : catalan k ≤ k.centralBinom := by omega
  exact_mod_cast h'.trans (Nat.centralBinom_le_four_pow k)

private lemma extent_moment_bound {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 2), i ≠ 0 → discretePileUpDrive x A τ i = 0) (k : ℕ) :
    pileUpEmpiricalMoment x A τ k ≤ (catalan k : ℝ) * (1 + 1 / ((n : ℝ) + 1)) ^ k := by
  let M := pileUpEmpiricalMoment x A τ
  let N := (n : ℝ) + 1
  let D := 1 + 1 / N
  have hN : 0 < N := by positivity
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD₀ : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1).trans hD
  have hnonneg (j : ℕ) : 0 ≤ M j := extent_moment_nonneg x A τ hA hτ hx j
  change M k ≤ (catalan k : ℝ) * D ^ k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [M, discretePileUp_moment_zero]
    | succ k =>
        have hrec := discretePileUp_moment_recurrence x A τ k hA hτ hx hbal
        change M (k + 1) = (∑ r : Fin (k + 1), M r * M (k - r)) +
          (1 - (k : ℝ)) * M k / N at hrec
        by_cases hk : k = 0
        · subst k
          have h0 : M 0 = 1 := discretePileUp_moment_zero x A τ
          simpa [h0, D, Fin.sum_univ_one] using hrec.le
        have hc : (1 - (k : ℝ)) * M k / N ≤ 0 := by
          have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁) (hnonneg k)) hN.le
        have hC : (∑ r : Fin (k + 1), (catalan r : ℝ) * (catalan (k - r) : ℝ)) =
            (catalan (k + 1) : ℝ) := by exact_mod_cast (catalan_succ k).symm
        calc
          M (k + 1) ≤ ∑ r : Fin (k + 1), M r * M (k - r) := hrec.trans_le (add_le_of_nonpos_right hc)
          _ ≤ ∑ r : Fin (k + 1), ((catalan r : ℝ) * D ^ (r : ℕ)) *
              ((catalan (k - r) : ℝ) * D ^ (k - r)) := by
            apply Finset.sum_le_sum
            intro r _
            exact mul_le_mul (ih r r.isLt) (ih (k - r) (by omega)) (hnonneg _) (by positivity)
          _ = (catalan (k + 1) : ℝ) * D ^ k := by
            rw [← hC, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            calc
              _ = ((catalan r : ℝ) * (catalan (k - r) : ℝ)) *
                  (D ^ (r : ℕ) * D ^ (k - r)) := by ring
              _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ r.isLt)]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg hD₀ _) hD

/-- A finite upper bound for every normalized mobile position. -/
theorem discretePileUp_normalized_site_le {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (hbal : ∀ i : Fin (n + 2), i ≠ 0 → discretePileUpDrive x A τ i = 0)
    (i : Fin (n + 1)) :
    pileUpNormalizedPosition x A τ i ≤ 4 * (1 + 1 / ((n : ℝ) + 1)) := by
  let N := (n : ℝ) + 1
  let D := 1 + 1 / N
  let B := 4 * D
  let z := pileUpNormalizedPosition x A τ
  have hN : 0 < N := by positivity
  have hD : 0 < D := by positivity
  have hB : 0 < B := by positivity
  have hz (j : Fin (n + 1)) : 0 < z j := normalized_extent_pos x A τ hA hτ hx j
  change z i ≤ B
  by_contra! hbig
  have hpow (k : ℕ) : (z i) ^ k ≤ N * B ^ k := by
    have hsum : (z i) ^ k ≤ ∑ j : Fin (n + 1), (z j) ^ k :=
      Finset.single_le_sum (fun j _ => pow_nonneg (hz j).le _) (Finset.mem_univ i)
    have hM : (∑ j : Fin (n + 1), (z j) ^ k) = N * pileUpEmpiricalMoment x A τ k := by
      unfold pileUpEmpiricalMoment
      change _ = N * ((∑ j : Fin (n + 1), (z j) ^ k) / N)
      field_simp [hN.ne']
    rw [hM] at hsum
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hN.le)
    calc
      _ ≤ (catalan k : ℝ) * D ^ k := extent_moment_bound x A τ hA hτ hx hbal k
      _ ≤ (4 : ℝ) ^ k * D ^ k := mul_le_mul_of_nonneg_right (catalan_extent_four_pow k) (by positivity)
      _ = B ^ k := (mul_pow _ _ _).symm
  have hr₀ : 0 ≤ B / z i := div_nonneg hB.le (hz i).le
  have hr₁ : B / z i < 1 := (div_lt_one (hz i)).mpr hbig
  have hsmall : Tendsto (fun k : ℕ => N * (B / z i) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul N
  obtain ⟨k, hk⟩ := (hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  have hl : 1 ≤ N * (B / z i) ^ k := by
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos (hz i) _)).mpr (by simpa using hpow k)
  exact (not_lt_of_ge hl) hk

private noncomputable def extentCutoff (b u : ℝ) : ℝ := max 0 (min 1 (u - b))

private lemma extentCutoff_continuous (b : ℝ) : Continuous (extentCutoff b) :=
  continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

private lemma extentCutoff_nonneg (b u : ℝ) : 0 ≤ extentCutoff b u := le_max_left _ _

private lemma extentCutoff_le_one (b u : ℝ) : extentCutoff b u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma extentCutoff_zero {b u : ℝ} (h : u ≤ b) : extentCutoff b u = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))

private lemma extentCutoff_continuum_pos (b : ℝ) (hb : b < 4) :
    0 < pileUpContinuumTest (extentCutoff b) := by
  have hiρ : IntegrableOn (pileUpDensity 4) (Ioo (0 : ℝ) 4) := by
    by_contra h
    have hz : (∫ u in Ioo (0 : ℝ) 4, pileUpDensity 4 u) = 0 := integral_undef h
    rw [pileUpDensity_integral 4 (by norm_num)] at hz
    exact (show 0 < Real.pi * 4 / 2 by positivity).ne' hz
  let g (u : ℝ) := extentCutoff b u * pileUpDensity 4 u
  have hmρ : Measurable (pileUpDensity 4) := by unfold pileUpDensity; fun_prop
  have hgi : IntegrableOn g (Ioo (0 : ℝ) 4) := by
    refine hiρ.mono' ((extentCutoff_continuous b).measurable.mul hmρ).aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by
      have hρ : 0 ≤ pileUpDensity 4 u := Real.sqrt_nonneg _
      change ‖extentCutoff b u * pileUpDensity 4 u‖ ≤ pileUpDensity 4 u
      rw [Real.norm_of_nonneg (mul_nonneg (extentCutoff_nonneg b u) hρ)]
      exact mul_le_of_le_one_left hρ (extentCutoff_le_one b u)
  have hg₀ (u : ℝ) : 0 ≤ g u := mul_nonneg (extentCutoff_nonneg b u) (Real.sqrt_nonneg _)
  have hgs : Ioo (max 0 b) 4 ⊆ Function.support g ∩ Ioo (0 : ℝ) 4 := by
    intro u hu
    have hu₀ : 0 < u := (le_max_left 0 b).trans_lt hu.1
    have hub : b < u := (le_max_right 0 b).trans_lt hu.1
    have hcut : 0 < extentCutoff b u :=
      (lt_min (by norm_num) (sub_pos.mpr hub)).trans_le (le_max_right _ _)
    have hρ : 0 < pileUpDensity 4 u := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hu.2) hu₀)
    exact ⟨(mul_pos hcut hρ).ne', ⟨hu₀, hu.2⟩⟩
  have hm : 0 < (volume : Measure ℝ) (Ioo (max 0 b) 4) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (by norm_num) hb))
  have hgi' : 0 < ∫ u in Ioo (0 : ℝ) 4, g u :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg₀) hgi).2
      (hm.trans_le (measure_mono hgs))
  exact mul_pos (by positivity) hgi'

private lemma last_site_eventually_gt (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (b : ℝ) (hb : b < 4) :
    ∀ᶠ n in atTop, b < pileUpNormalizedPosition (x n) A τ (Fin.last n) := by
  have h := discretePileUp_bounded_continuous_test_tendsto x A τ hA hτ hx hbal
    (extentCutoff b) (extentCutoff_continuous b) 1 (fun u => by
      rw [abs_of_nonneg (extentCutoff_nonneg b u)]
      exact extentCutoff_le_one b u)
  filter_upwards [h.eventually (Ioi_mem_nhds (extentCutoff_continuum_pos b hb))] with n hn
  by_contra! hmax
  have hzero (i : Fin (n + 1)) : extentCutoff b (pileUpNormalizedPosition (x n) A τ i) = 0 :=
    extentCutoff_zero (((normalized_extent_mono (x n) A τ hA hτ (hx n)).monotone (Fin.le_last i)).trans hmax)
  have hz : pileUpEmpiricalTest (x n) A τ (extentCutoff b) = 0 := by simp [pileUpEmpiricalTest, hzero]
  change 0 < pileUpEmpiricalTest (x n) A τ (extentCutoff b) at hn
  exact hn.ne' hz

/-- The true normalized last site of the finite equilibrium converges to
the right endpoint of the continuum profile. -/
theorem discretePileUp_last_site_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0) :
    Tendsto (fun n => pileUpNormalizedPosition (x n) A τ (Fin.last n)) atTop (𝓝 4) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ => 4 * (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 4) := by
    simpa only [one_div, Function.comp_apply, add_zero, mul_one] using
      ((tendsto_inv_atTop_zero.comp hN).const_add 1).const_mul 4
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [last_site_eventually_gt x A τ hA hτ hx hbal (4 - ε) (by linarith),
    htop.eventually (Iio_mem_nhds (show (4 : ℝ) < 4 + ε by linarith))] with n hlo hup
  have hmax := discretePileUp_normalized_site_le (x n) A τ hA hτ (hx n) (hbal n) (Fin.last n)
  have hup' : pileUpNormalizedPosition (x n) A τ (Fin.last n) < 4 + ε := hmax.trans_lt hup
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hup']

/-- Dimensional extent per mobile site and its inverse for the same
actual family of ordered glide equilibria. -/
theorem discretePileUp_extent_count_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0) :
    Tendsto (fun n : ℕ => discretePileUpExtent (x n) / ((n : ℝ) + 1)) atTop (𝓝 (2 * A / τ)) ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) / discretePileUpExtent (x n)) atTop
        (𝓝 (τ / (2 * A))) := by
  have hz := discretePileUp_last_site_tendsto x A τ hA hτ hx hbal
  have hc := hz.const_mul (A / (2 * τ))
  have hlim : A / (2 * τ) * 4 = 2 * A / τ := by field_simp [hτ.ne'] <;> ring
  rw [hlim] at hc
  have hfirst : Tendsto (fun n : ℕ => discretePileUpExtent (x n) / ((n : ℝ) + 1)) atTop
      (𝓝 (2 * A / τ)) := by
    refine hc.congr' (Eventually.of_forall fun n => ?_)
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := by rfl
    unfold pileUpNormalizedPosition pileUpScaledPosition discretePileUpExtent
    rw [hlast]
    have hN : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hA.ne', hτ.ne', hN]
  refine ⟨hfirst, ?_⟩
  simpa only [Function.comp_apply, inv_div] using
    hfirst.inv₀ (show 2 * A / τ ≠ 0 by positivity)

end Coelestis.Elasticity
