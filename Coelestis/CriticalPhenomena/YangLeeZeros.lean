import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# CP-07 · Yang–Lee analyticity in a zero-free disk

Translate and rescale fugacity so that the point of interest is zero and the disk
being tested is the unit disk. Finite-volume data are roots listed with multiplicity.
The partition polynomial is normalized by its nonzero value at the center.
Its reduced pressure difference is the real part of a sum of local logarithms,
weighted by inverse volume. The hypothesis of bounded degree per volume and an
eventual zero-free disk give a uniform bound on the coefficients of these logarithms.
If the normalized inverse-root moments converge coefficientwise, dominated
convergence then gives the pressure limit, and the bound gives its analytic extension.

The convergence of inverse-root moments is explicit. The result does not prove
that premise from general thermodynamic hypotheses, or a model-specific zero locus.
The root lists must be nonzero for their entries to represent zeros of the
center-normalized polynomial.
-/

namespace Coelestis.CriticalPhenomena

open Filter Metric Set
open scoped BigOperators Topology

/-- Partition polynomial divided by its value at the chosen center. Each root is
given in coordinates relative to that center and in units of the disk radius. -/
noncomputable def yangLeePartition {d : ℕ} (roots : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∏ j, (1 - z / roots j)

/-- Taylor coefficients of the normalized logarithm. The zero-degree term is zero
because the polynomial is normalized at the center. -/
noncomputable def yangLeeCoeff {d : ℕ} (roots : Fin d → ℂ) (w : ℝ) (k : ℕ) : ℂ :=
  -(w : ℂ) * ∑ j, (roots j)⁻¹ ^ k / (k : ℂ)

private lemma yangLee_factor_ne {r z : ℂ} (hr : 1 ≤ ‖r‖) (hz : ‖z‖ < 1) :
    1 - z / r ≠ 0 := by
  have hr0 : r ≠ 0 := by intro h; norm_num [h] at hr
  intro h
  have heq : z = r := (div_eq_one_iff_eq hr0).mp (sub_eq_zero.mp h).symm
  exact (not_lt_of_ge hr) (heq ▸ hz)

/-- The pressure power series in a zero-free disk recovers the real logarithm of
the modulus of the center-normalized finite-volume partition polynomial. -/
theorem yangLee_pressureSeries {d : ℕ} (roots : Fin d → ℂ) (w : ℝ)
    (hroots : ∀ j, 1 ≤ ‖roots j‖) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, yangLeeCoeff roots w k * z ^ k).re =
      w * Real.log ‖yangLeePartition roots z‖ := by
  have hj (j : Fin d) :
      HasSum (fun k : ℕ => (z / roots j) ^ k / (k : ℂ))
        (-Complex.log (1 - z / roots j)) := by
    apply Complex.hasSum_taylorSeries_neg_log
    rw [norm_div]
    exact (div_le_self (norm_nonneg _) (hroots j)).trans_lt hz
  have hs := (hasSum_sum (s := Finset.univ) (fun j _ => hj j)).mul_left (-(w : ℂ))
  have hcongr (k : ℕ) : yangLeeCoeff roots w k * z ^ k =
      -(w : ℂ) * ∑ j, (z / roots j) ^ k / (k : ℂ) := by
    rw [yangLeeCoeff, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [div_eq_mul_inv, mul_pow]
    ring
  simp_rw [hcongr]
  rw [hs.tsum_eq]
  simp only [Finset.sum_neg_distrib, mul_neg, neg_mul, neg_neg, Complex.re_ofReal_mul]
  rw [yangLeePartition, norm_prod, Real.log_prod]
  · congr 1
    exact (map_sum Complex.reCLM (fun j => Complex.log (1 - z / roots j))
      Finset.univ).trans (Finset.sum_congr rfl fun j _ => Complex.log_re _)
  · exact fun j _ => norm_ne_zero_iff.mpr (yangLee_factor_ne (hroots j) hz)

/-- A uniform bound on the number of roots per volume bounds each Taylor
coefficient on the rescaled zero-free disk. -/
theorem yangLee_coeff_norm_le {d : ℕ} (roots : Fin d → ℂ) {w : ℝ} (hw : 0 ≤ w)
    (hroots : ∀ j, 1 ≤ ‖roots j‖) (k : ℕ) :
    ‖yangLeeCoeff roots w k‖ ≤ w * d := by
  cases k with
  | zero =>
    simp only [yangLeeCoeff, Nat.cast_zero, div_zero, Finset.sum_const_zero, mul_zero, norm_zero]
    exact mul_nonneg hw (Nat.cast_nonneg _)
  | succ k =>
    rw [yangLeeCoeff, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    apply mul_le_mul_of_nonneg_left _ hw
    calc
      _ ≤ ∑ j : Fin d, ‖(roots j)⁻¹ ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_div, norm_pow, norm_inv, Complex.norm_natCast]
        have hinv : ‖roots j‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hroots j)
        have hp : ‖roots j‖⁻¹ ^ (k + 1) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _)) hinv
        have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        exact (div_le_self (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _) hk).trans hp
      _ = d := by simp

/-- Under coefficientwise convergence of the normalized inverse-root moments,
the eventual zero-free disk yields analytic limiting pressure there. The real
part of the analytic function is the limit of the finite-volume pressure
differences at every point of the disk. -/
theorem yangLee_analyticPressure {d : ℕ → ℕ} (roots : ∀ n, Fin (d n) → ℂ)
    (w : ℕ → ℝ) (c : ℕ → ℂ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hroots : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖roots n j‖)
    (hmoments : ∀ k, Tendsto (fun n => yangLeeCoeff (roots n) (w n) k) atTop (𝓝 (c k))) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) z‖)
          atTop (𝓝 (P z).re) := by
  have hcoeff : ∀ᶠ n in atTop, ∀ k, ‖yangLeeCoeff (roots n) (w n) k‖ ≤ M := by
    filter_upwards [hvolume, hroots] with n hv hr
    exact fun k => (yangLee_coeff_norm_le _ hv.1 hr k).trans hv.2
  have hlim (k : ℕ) : ‖c k‖ ≤ M :=
    le_of_tendsto ((continuous_norm.tendsto _).comp (hmoments k)) (hcoeff.mono fun _ h => h k)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hradius : 1 ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) M (fun k => ?_)
    simpa [p, FormalMultilinearSeries.ofScalars_norm] using hlim k
  refine ⟨p.sum, ?_, ?_⟩
  · refine p.analyticOnNhd.mono ?_
    rw [← Metric.eball_ofReal]
    exact Metric.eball_subset_eball (by simpa using hradius)
  intro z hz
  have hzn : ‖z‖ < 1 := by simpa [ball, dist_zero_right] using hz
  have ht : Tendsto (fun n => ∑' k : ℕ, yangLeeCoeff (roots n) (w n) k * z ^ k)
      atTop (𝓝 (p.sum z)) := by
    change Tendsto _ atTop (𝓝 (FormalMultilinearSeries.ofScalarsSum c z))
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one (norm_nonneg z) hzn).mul_left M)
      (fun k => (hmoments k).mul_const (z ^ k)) ?_
    filter_upwards [hcoeff] with n hn k
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hn k) (pow_nonneg (norm_nonneg _) _)
  refine ((Complex.continuous_re.tendsto _).comp ht).congr' ?_
  filter_upwards [hroots] with n hn
  exact yangLee_pressureSeries (roots n) (w n) hn hzn

/-- A nonanalytic real pressure limit forces roots into the test disk at
arbitrarily large volumes, under the degree and inverse-root moment hypotheses.
The root lists are eventually nonzero, and the conclusion identifies actual
zeros of the normalized polynomial. The radius is arbitrary through the choice
of fugacity units. -/
theorem yangLee_frequentRoots_of_not_analytic {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) (c : ℕ → ℂ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hcenter : ∀ᶠ n in atTop, ∀ j, roots n j ≠ 0)
    (hmoments : ∀ k, Tendsto (fun n => yangLeeCoeff (roots n) (w n) k) atTop (𝓝 (c k)))
    {p : ℝ → ℝ}
    (hlimit : ∀ x ∈ ball (0 : ℝ) 1,
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x)))
    (hsing : ¬ AnalyticAt ℝ p 0) :
    ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < 1 ∧ yangLeePartition (roots n) (roots n j) = 0 := by
  have hfreq : ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < 1 := by
    simp only [← not_le, ← not_forall, ← Filter.not_eventually]
    intro hroots
    obtain ⟨P, hP, hconv⟩ := yangLee_analyticPressure roots w c hvolume hroots hmoments
    let q : ℝ → ℝ := fun x => (P (x : ℂ)).re
    have hq : AnalyticAt ℝ q 0 := by
      have hP₀ : AnalyticAt ℝ P (0 : ℂ) :=
        (hP 0 (mem_ball_self zero_lt_one)).restrictScalars
      have hP₀' : AnalyticAt ℝ P (Complex.ofRealCLM 0) := by simpa using hP₀
      have hcomp := hP₀'.comp (Complex.ofRealCLM.analyticAt (0 : ℝ))
      exact (Complex.reCLM.analyticAt _).comp hcomp
    apply hsing
    refine hq.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) (show 0 < 1 by norm_num)] with x hx
    have hxC : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, Complex.norm_real] using hx
    exact tendsto_nhds_unique (hconv (x : ℂ) hxC) (hlimit x hx)
  refine (hfreq.and_eventually hcenter).mono ?_
  rintro n ⟨⟨j, hj⟩, hn⟩
  refine ⟨j, hj, ?_⟩
  unfold yangLeePartition
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hn j]

end Coelestis.CriticalPhenomena
