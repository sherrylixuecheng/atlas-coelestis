import Coelestis.AdvancedQuantum.AharonovBohmL2Gauge
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# QA-11 · Density of the punctured Cartesian core in L²

Start from smooth compactly supported L² approximants and remove the
origin with a smooth bump. The removed term has L² norm bounded by the
original approximant on a small closed ball. The ball measure can be
arbitrarily small because the origin is a null singleton.

This supplies density of the actual core but leaves the symmetry and
closed-extension analyses to separate results. Physical background is
Aharonov and Bohm (1959), doi:10.1103/physrev.115.485.
Catalogue parent QA-11. Written by GPT-6.2 Sol medium.
-/

open Complex Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology
set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

private theorem exists_small_origin_ball {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ abPuncturedVolume (closedBall 0 r) ≤ δ := by
  have hT : Tendsto (fun r : ℝ => abPuncturedVolume (cthickening r ({0} : Set ℂ)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_measure_cthickening_of_isCompact
      (μ := abPuncturedVolume) (isCompact_singleton (x := (0 : ℂ)))
    simpa only [abPuncturedVolume, restrict_compl_singleton, measure_singleton] using
      h.mono_left nhdsWithin_le_nhds
  have hSmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), abPuncturedVolume (cthickening r {0}) < δ :=
    (tendsto_order.1 hT).2 δ hδ
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hMeasure⟩ := (hPos.and hSmall).exists
  refine ⟨r, hr, ?_⟩
  simpa only [cthickening_singleton (0 : ℂ) hr.le] using hMeasure.le

private theorem puncture_smooth_approximation (f : ABPlaneL2) (ψ : ℂ → ℂ)
    (hf : (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ)
    (hCompact : HasCompactSupport ψ) (hSmooth : ContDiff ℝ ∞ ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ABPlaneL2, (∃ χ : ℂ → ℂ, abCartesianCore χ ∧
      (g : ℂ → ℂ) =ᵐ[abPuncturedVolume] χ) ∧ dist f g < ε := by
  have hψ : MemLp ψ 2 abPuncturedVolume :=
    hSmooth.continuous.memLp_of_hasCompactSupport hCompact
  have hHalf : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hIndicator⟩ :=
    hψ.eLpNorm_indicator_le (by norm_num) (by norm_num) (ENNReal.ofReal_pos.mpr hHalf)
  obtain ⟨r, hr, hBall⟩ := exists_small_origin_ball hδ
  let b : ContDiffBump (0 : ℂ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let χ : ℂ → ℂ := fun z => ψ z * (1 - (b z : ℂ))
  have hχSmooth : ContDiff ℝ ∞ χ :=
    hSmooth.mul (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp b.contDiff))
  have hχCompact : HasCompactSupport χ := hCompact.of_isClosed_subset
    (isClosed_tsupport χ) tsupport_mul_subset_left
  have hχOutside : tsupport χ ⊆ (ball (0 : ℂ) (r / 2))ᶜ := by
    refine closure_minimal ?_ isOpen_ball.isClosed_compl
    intro z hz hzBall
    have hzClosed : z ∈ closedBall (0 : ℂ) b.rIn :=
      mem_closedBall.mpr (mem_ball.mp hzBall).le
    have hbOne : b z = 1 := b.one_of_mem_closedBall hzClosed
    exact hz (by simp [χ, hbOne])
  have hχCore : abCartesianCore χ :=
    ⟨hχSmooth, hχCompact, fun hz => hχOutside hz (mem_ball_self (half_pos hr))⟩
  have hχ : MemLp χ 2 abPuncturedVolume :=
    hχSmooth.continuous.memLp_of_hasCompactSupport hχCompact
  let g := hχ.toLp χ
  refine ⟨g, ⟨χ, hχCore, hχ.coeFn_toLp⟩, ?_⟩
  have hDiff : ((f : ℂ → ℂ) - (g : ℂ → ℂ)) =ᵐ[abPuncturedVolume]
      fun z => (b z : ℂ) * ψ z := by
    filter_upwards [hf, hχ.coeFn_toLp] with z hF hG
    change f z - g z = _
    rw [hF, hG]
    dsimp only [χ]
    ring
  have hBound : eLpNorm (fun z => (b z : ℂ) * ψ z) 2 abPuncturedVolume ≤
      eLpNorm ((closedBall (0 : ℂ) r).indicator ψ) 2 abPuncturedVolume := by
    have hCont : Continuous (fun z => (b z : ℂ) * ψ z) :=
      (Complex.ofRealCLM.continuous.comp b.continuous).mul hSmooth.continuous
    refine eLpNorm_mono_ae hCont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · rw [indicator_of_mem hz, norm_mul, Complex.norm_of_nonneg b.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
    · have hbZero : b z = 0 := b.zero_of_le_dist (not_le.mp hz).le
      simp [indicator_of_notMem hz, hbZero]
  have hNorm : eLpNorm ((f : ℂ → ℂ) - (g : ℂ → ℂ)) 2 abPuncturedVolume ≤
      ENNReal.ofReal (ε / 2) :=
    (eLpNorm_congr_ae hDiff).le.trans
      (hBound.trans (hIndicator _ measurableSet_closedBall.nullMeasurableSet hBall))
  rw [Lp.dist_def]
  have hToReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
  rw [ENNReal.toReal_ofReal hHalf.le] at hToReal
  exact hToReal.trans_lt (half_lt_self hε)

theorem ab_cartesian_L2_punctured_core_dense :
    Dense {f : ABPlaneL2 | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧
      (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ} := by
  let s : Set ABPlaneL2 :=
    {f | ∃ ψ : ℂ → ℂ, (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ ∧
      HasCompactSupport ψ ∧ ContDiff ℝ ∞ ψ}
  let t : Set ABPlaneL2 :=
    {f | ∃ ψ : ℂ → ℂ, abCartesianCore ψ ∧ (f : ℂ → ℂ) =ᵐ[abPuncturedVolume] ψ}
  have hDense : Dense s := Lp.dense_hasCompactSupport_contDiff (by norm_num)
  have hIncluded : closure s ⊆ closure t := by
    refine closure_minimal ?_ isClosed_closure
    rintro f ⟨ψ, hF, hCompact, hSmooth⟩
    exact Metric.mem_closure_iff.mpr
      (fun ε hε => puncture_smooth_approximation f ψ hF hCompact hSmooth hε)
  exact fun f => hIncluded (hDense f)

end Coelestis.AdvancedQuantum
