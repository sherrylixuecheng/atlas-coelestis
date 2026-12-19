import Coelestis.CriticalPhenomena.YangLeeZeros

/-!
# CP-07 · Yang–Lee zero accumulation at a nonanalytic pressure point

Use centered fugacity coordinates and finite-volume partition polynomials
normalized at the center, with roots listed with multiplicity. The normalized
degree is eventually bounded. If a disk is eventually free of roots, compactness
of the countable product of coefficient disks gives a convergent subsequence of
the pressure coefficients. Its analytic limit agrees with the assumed pointwise
real thermodynamic pressure by uniqueness of limits. Rescaling arbitrarily small
disks then shows that nonanalyticity forces actual partition zeros arbitrarily
near the center at arbitrarily large volumes.

The real thermodynamic limit is a hypothesis. The statements give a necessary
condition for its nonanalyticity and do not establish a model-specific zero locus.
-/

namespace Coelestis.CriticalPhenomena

open Filter Metric Set
open scoped Topology

/-- Eventual zero exclusion yields a holomorphic extension of the pointwise real
pressure limit in the chosen disk. Compactness supplies the coefficient subsequence
from the normalized degree bound. -/
theorem yangLee_analyticExtension_of_zeroFree {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hroots : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖roots n j‖)
    {p : ℝ → ℝ}
    (hlimit : ∀ x ∈ ball (0 : ℝ) 1,
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x))) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (ball 0 1) ∧
      ∀ x ∈ ball (0 : ℝ) 1, (P (x : ℂ)).re = p x := by
  let coeff (n k : ℕ) := yangLeeCoeff (roots n) (w n) k
  have hcompact : IsCompact (univ.pi fun _ : ℕ => closedBall (0 : ℂ) M) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 M
  have hcoeff : ∀ᶠ n in atTop, coeff n ∈ univ.pi fun _ : ℕ => closedBall (0 : ℂ) M := by
    filter_upwards [hvolume, hroots] with n hv hr
    intro k _
    simpa [coeff, mem_closedBall, dist_zero_right] using
      (yangLee_coeff_norm_le _ hv.1 hr k).trans hv.2
  obtain ⟨c, _, φ, hφ, hconv⟩ :=
    hcompact.isSeqCompact.subseq_of_frequently_in hcoeff.frequently
  obtain ⟨P, hP, hpressure⟩ := yangLee_analyticPressure
    (fun n => roots (φ n)) (w ∘ φ) c
    (hφ.tendsto_atTop.eventually hvolume) (hφ.tendsto_atTop.eventually hroots)
    (fun k => tendsto_pi_nhds.mp hconv k)
  refine ⟨P, hP, fun x hx => ?_⟩
  have hxC : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_zero_right, Complex.norm_real] using hx
  exact tendsto_nhds_unique (hpressure (x : ℂ) hxC) ((hlimit x hx).comp hφ.tendsto_atTop)

/-- A nonanalytic real thermodynamic pressure at the chosen center forces an
actual partition zero inside every disk about that center at arbitrarily large
volumes. Nonzero listed roots express the normalization at the center. -/
theorem yangLee_zeros_accumulate_of_not_analytic {d : ℕ → ℕ}
    (roots : ∀ n, Fin (d n) → ℂ) (w : ℕ → ℝ) {M : ℝ}
    (hvolume : ∀ᶠ n in atTop, 0 ≤ w n ∧ w n * d n ≤ M)
    (hcenter : ∀ᶠ n in atTop, ∀ j, roots n j ≠ 0)
    {p : ℝ → ℝ}
    (hlimit : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ),
      Tendsto (fun n => w n * Real.log ‖yangLeePartition (roots n) (x : ℂ)‖)
        atTop (𝓝 (p x)))
    (hsing : ¬ AnalyticAt ℝ p 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < ε ∧ yangLeePartition (roots n) (roots n j) = 0 := by
  have hfreq : ∃ᶠ n in atTop, ∃ j, ‖roots n j‖ < ε := by
    simp only [← not_le, ← not_forall, ← Filter.not_eventually]
    intro hroots
    obtain ⟨δ, hδ, hlimitδ⟩ := Metric.eventually_nhds_iff.mp hlimit
    let r := min ε δ
    have hr : 0 < r := lt_min hε hδ
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    let scaled (n : ℕ) (j : Fin (d n)) := roots n j / (r : ℂ)
    have hscaled : ∀ᶠ n in atTop, ∀ j, 1 ≤ ‖scaled n j‖ := by
      filter_upwards [hroots] with n hn j
      change 1 ≤ ‖roots n j / (r : ℂ)‖
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        le_div_iff₀ hr, one_mul]
      exact (min_le_left ε δ).trans (hn j)
    have hpartition (n : ℕ) (x : ℝ) :
        yangLeePartition (scaled n) (x : ℂ) =
          yangLeePartition (roots n) ((r * x : ℝ) : ℂ) := by
      unfold yangLeePartition
      apply Finset.prod_congr rfl
      intro j _
      change 1 - (x : ℂ) / (roots n j / (r : ℂ)) = _
      rw [div_div_eq_mul_div, Complex.ofReal_mul, mul_comm (r : ℂ) (x : ℂ)]
    obtain ⟨P, hP, hagree⟩ := yangLee_analyticExtension_of_zeroFree scaled w hvolume hscaled
      (p := fun x => p (r * x)) (fun x hx => by
        simp_rw [hpartition]
        apply hlimitδ
        have hnx : |x| < 1 := by simpa [mem_ball, Real.dist_eq] using hx
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hr]
        exact (mul_lt_of_lt_one_right hr hnx).trans_le (min_le_right ε δ))
    let q : ℝ → ℝ := fun x => (P (x : ℂ)).re
    have hq : AnalyticAt ℝ q 0 := by
      have hP₀ : AnalyticAt ℝ P (Complex.ofRealCLM 0) := by
        simpa using (hP 0 (mem_ball_self zero_lt_one)).restrictScalars (𝕜 := ℝ)
      exact (Complex.reCLM.analyticAt _).comp (hP₀.comp (Complex.ofRealCLM.analyticAt 0))
    have hdiv : AnalyticAt ℝ (fun x : ℝ => x / r) 0 :=
      analyticAt_id.div_const
    have hq0 : AnalyticAt ℝ q ((fun x : ℝ => x / r) 0) := by simpa using hq
    have hcomp : AnalyticAt ℝ (q ∘ fun x : ℝ => x / r) 0 :=
      AnalyticAt.comp (f := fun x : ℝ => x / r) (x := 0) hq0 hdiv
    apply hsing
    refine hcomp.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) hr] with x hx
    have hxr : x / r ∈ ball (0 : ℝ) 1 := by
      simp only [mem_ball, Real.dist_eq, sub_zero] at hx ⊢
      rwa [abs_div, abs_of_pos hr, div_lt_iff₀ hr, one_mul]
    have hcancel : r * (x / r) = x := by field_simp
    simpa [Function.comp_def, q, hcancel] using hagree (x / r) hxr
  refine (hfreq.and_eventually hcenter).mono ?_
  rintro n ⟨⟨j, hj⟩, hn⟩
  refine ⟨j, hj, ?_⟩
  unfold yangLeePartition
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hn j])

end Coelestis.CriticalPhenomena
