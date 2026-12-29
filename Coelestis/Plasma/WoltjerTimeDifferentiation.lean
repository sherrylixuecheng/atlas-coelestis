import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# PL-12 · Classical time derivatives as strong (L^2) derivatives

On finite volume supported on a compact set, continuity of the pointwise
time derivative jointly in time and space makes the mean-value remainder
uniform in space. The (L^2) norm of this remainder is bounded by its
uniform norm times the square root of the mass. Thus the pointwise
derivative represents the strong (L^2) derivative of the field curve.
Catalogue parent: PL-12. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Coelestis.Plasma

/-- A jointly continuous pointwise time derivative on a compact spatial support
induces the strong (L^2) time derivative. -/
theorem woltjer_l2_time_derivative {X E : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) (hS : IsCompact S)
    (hSupport : ∀ᵐ x ∂μ, x ∈ S)
    (I : Set ℝ) (hI : IsOpen I) (F G : ℝ → X → E)
    (hF : ∀ t, Continuous (F t))
    (hG : Continuous (fun p : ℝ × X => G p.1 p.2))
    (hPoint : ∀ t ∈ I, ∀ x ∈ S, HasDerivAt (fun u => F u x) (G t x) t) :
    ∃ A D : ℝ → Lp E 2 μ, (∀ t, (A t : X → E) =ᵐ[μ] F t) ∧
      (∀ t, (D t : X → E) =ᵐ[μ] G t) ∧
        ∀ t ∈ I, HasDerivAt A (D t) t := by
  have hMem {f : X → E} (hf : Continuous f) : MemLp f 2 μ := by
    obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
    exact MemLp.of_bound hf.stronglyMeasurable.aestronglyMeasurable M
      (hSupport.mono fun x hx => hM x hx)
  have hGAt (t : ℝ) : Continuous (G t) :=
    hG.comp (continuous_const.prodMk continuous_id)
  let A (t : ℝ) : Lp E 2 μ := (hMem (hF t)).toLp (F t)
  let D (t : ℝ) : Lp E 2 μ := (hMem (hGAt t)).toLp (G t)
  have hA (t : ℝ) : (A t : X → E) =ᵐ[μ] F t := (hMem (hF t)).coeFn_toLp
  have hD (t : ℝ) : (D t : X → E) =ᵐ[μ] G t := (hMem (hGAt t)).coeFn_toLp
  refine ⟨A, D, hA, hD, fun t ht => HasDerivAt.of_isLittleO ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := (measureUnivNNReal μ : ℝ) ^ (ENNReal.toReal (2 : ℝ≥0∞))⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let ε := c / (M + 1)
  have hε : 0 < ε := div_pos hc (by linarith)
  obtain ⟨ρ, hρ, hρI⟩ := Metric.isOpen_iff.mp hI t ht
  let J := Icc (t - ρ / 2) (t + ρ / 2)
  have hJ : IsCompact J := isCompact_Icc
  obtain ⟨r, hr, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    ((hJ.prod hS).uniformContinuousOn_of_continuous hG.continuousOn) ε hε
  let δ := min (ρ / 2) (r / 2)
  have hδ : 0 < δ := lt_min (half_pos hρ) (half_pos hr)
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδr : δ ≤ r / 2 := min_le_right _ _
  let J' := Icc (t - δ) (t + δ)
  have ht' : t ∈ J' := ⟨by linarith, by linarith⟩
  have hNear (u : ℝ) (hu : u ∈ J') : dist u t ≤ δ := by
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  have hJ'I (u : ℝ) (hu : u ∈ J') : u ∈ I :=
    hρI (mem_ball.mpr ((hNear u hu).trans_lt (by linarith)))
  have hJ'J (u : ℝ) (hu : u ∈ J') : u ∈ J :=
    ⟨by linarith only [hu.1, hδρ], by linarith only [hu.2, hδρ]⟩
  have hPointRem (u : ℝ) (hu : u ∈ J') (x : X) (hx : x ∈ S) :
      ‖F u x - F t x - (u - t) • G t x‖ ≤ ε * ‖u - t‖ := by
    let w (z : ℝ) := F z x - (z - t) • G t x
    have hw (z : ℝ) (hz : z ∈ J') : HasDerivAt w (G z x - G t x) z := by
      have he : w = ((fun u => F u x) - fun u => (u - t) • G t x) := by
        funext u
        rfl
      rw [he]
      simpa only [one_smul, id_eq] using (hPoint z (hJ'I z hz) x hx).sub
        (((hasDerivAt_id z).sub_const t).smul_const (G t x))
    have hb (z : ℝ) (hz : z ∈ J') : ‖deriv w z‖ ≤ ε := by
      rw [(hw z hz).deriv]
      have h := hUniform (z, x) ⟨hJ'J z hz, hx⟩ (t, x) ⟨hJ'J t ht', hx⟩
        (by rw [dist_prod_same_right]; exact (hNear z hz).trans_lt (by linarith))
      exact (by simpa only [dist_eq_norm] using h.le)
    have h := (convex_Icc (t - δ) (t + δ)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hw z hz).differentiableAt) hb ht' hu
    have he : w u - w t = F u x - F t x - (u - t) • G t x := by
      simp only [w, sub_self, zero_smul, sub_zero]
      abel
    rwa [he] at h
  filter_upwards [ball_mem_nhds t hδ] with u hu
  have hu' : u ∈ J' := by
    have hDist := abs_lt.mp (by simpa only [mem_ball, Real.dist_eq] using hu)
    exact ⟨by linarith only [hDist.1], by linarith only [hDist.2]⟩
  have hRem : ‖A u - A t - (u - t) • D t‖ ≤ M * (ε * ‖u - t‖) := by
    refine Lp.norm_le_of_ae_bound (mul_nonneg hε.le (norm_nonneg _)) ?_
    filter_upwards [Lp.coeFn_sub (A u - A t) ((u - t) • D t), Lp.coeFn_sub (A u) (A t),
      Lp.coeFn_smul (u - t) (D t), hA u, hA t, hD t, hSupport] with x hOuter hInner hScale huX htX hDX hx
    rw [hOuter, Pi.sub_apply, hInner, Pi.sub_apply, hScale, Pi.smul_apply, huX, htX, hDX]
    exact hPointRem u hu' x hx
  have hGain : M * ε ≤ c := by
    change M * (c / (M + 1)) ≤ c
    calc
      _ = (M * c) / (M + 1) := by ring
      _ ≤ c := (div_le_iff₀ (by linarith)).2 (by nlinarith only [hc])
  exact hRem.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hGain (norm_nonneg (u - t)))

end Coelestis.Plasma
