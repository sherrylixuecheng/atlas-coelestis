import Mathlib.Analysis.Calculus.ParametricIntegral
import Coelestis.SoftMatter.HelfrichParallelSurface

/-!
# PS-20 · Integrated Helfrich variation along parallel surfaces

On the fixed finite original-area measure, let the two measurable principal
curvatures have a common essential bound. The offset parameter is a uniform
outward normal displacement. Near zero both principal stretches are positive.
The rational density and its offset derivative are bounded on the compact box
of allowed curvature values and small offsets. This justifies moving the
derivative under the integral. The Gaussian modulus drops out of the result.

The theorem uses the prescribed principal-chart area and curvature laws of
a parallel offset. The construction of an embedded parallel surface, the
pressure-volume term, and spatially varying normal displacements lie outside
this result. Catalogue parent PS-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Set Filter
open scoped Topology

/-- The integrated surface energy is differentiable at zero uniform normal
displacement. Its first variation integrates the local density derivative
and is independent of the Gaussian modulus. -/
theorem helfrich_integrated_parallel_hasDerivAt
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (M : ℝ) (hM : 0 ≤ M) (hCurv : ∀ᵐ x ∂μ, |a x| ≤ M ∧ |b x| ≤ M)
    (κ κG c₀ σ : ℝ) :
    HasDerivAt (fun t => ∫ x, helfrichParallelDensity κ κG c₀ σ (a x) (b x) t ∂μ)
      (∫ x, (a x + b x) * (σ + κ / 2 * (c₀ ^ 2 - (a x - b x) ^ 2)) -
        2 * κ * c₀ * a x * b x ∂μ) 0 := by
  let δ : ℝ := 1 / (2 * (M + 1))
  have hDen : 0 < 2 * (M + 1) := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hDen
  let K : Set (ℝ × (ℝ × ℝ)) := Icc (-δ) δ ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hStretch (t k : ℝ) (ht : t ∈ Icc (-δ) δ) (hk : k ∈ Icc (-M) M) :
      0 < 1 + t * k := by
    have hδM : δ * M < 1 := by
      dsimp [δ]
      rw [one_div_mul_eq_div, div_lt_iff₀ hDen]
      linarith
    have htk : |t * k| ≤ δ * M := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ht) (abs_le.mpr hk) (abs_nonneg _) hδ.le
    linarith [(abs_le.mp htk).1]
  have hLeft (p : ℝ × (ℝ × ℝ)) (hp : p ∈ K) : 1 + p.1 * p.2.1 ≠ 0 :=
    (hStretch _ _ hp.1 hp.2.1).ne'
  have hRight (p : ℝ × (ℝ × ℝ)) (hp : p ∈ K) : 1 + p.1 * p.2.2 ≠ 0 :=
    (hStretch _ _ hp.1 hp.2.2).ne'
  let A (p : ℝ × (ℝ × ℝ)) := helfrichOffsetArea p.2.1 p.2.2 p.1
  let A' (p : ℝ × (ℝ × ℝ)) := p.2.1 + p.2.2 + 2 * p.1 * p.2.1 * p.2.2
  let F (p : ℝ × (ℝ × ℝ)) := helfrichParallelDensity κ κG c₀ σ p.2.1 p.2.2 p.1
  let D (p : ℝ × (ℝ × ℝ)) :=
    κ / 2 * ((p.2.1 - p.2.2) ^ 2 * (-(A' p) / (A p) ^ 2) -
      4 * c₀ * p.2.1 * p.2.2 + c₀ ^ 2 * A' p) + σ * A' p
  have hA (p : ℝ × (ℝ × ℝ)) (hp : p ∈ K) : A p ≠ 0 :=
    mul_ne_zero (hLeft _ hp) (hRight _ hp)
  have hF : ContinuousOn F K := by
    dsimp [F, helfrichParallelDensity, helfrichOffsetPrincipal, helfrichOffsetArea]
    fun_prop (disch := assumption)
  have hD : ContinuousOn D K := by
    have hACont : Continuous A := by dsimp [A, helfrichOffsetArea]; fun_prop
    have hAPrimeCont : Continuous A' := by dsimp [A']; fun_prop
    have hRatio : ContinuousOn (fun p => -A' p / A p ^ 2) K :=
      hAPrimeCont.neg.continuousOn.div (hACont.pow 2).continuousOn
        (fun p hp => pow_ne_zero 2 (hA p hp))
    have hSquare : Continuous (fun p : ℝ × (ℝ × ℝ) => (p.2.1 - p.2.2) ^ 2) := by
      fun_prop
    have hCross : Continuous (fun p : ℝ × (ℝ × ℝ) => 4 * c₀ * p.2.1 * p.2.2) := by
      fun_prop
    exact (continuousOn_const.mul (((hSquare.continuousOn.mul hRatio).sub
      hCross.continuousOn).add (continuousOn_const.mul hAPrimeCont.continuousOn))).add
        (continuousOn_const.mul hAPrimeCont.continuousOn)
  have hFM : Measurable F := by
    dsimp [F, helfrichParallelDensity, helfrichOffsetPrincipal, helfrichOffsetArea]
    fun_prop
  have hDM : Measurable D := by
    dsimp [D, A, A', helfrichOffsetArea]
    fun_prop
  have hPoint (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      ∀ᵐ x ∂μ, (t, (a x, b x)) ∈ K :=
    hCurv.mono fun _ hx => ⟨ht, abs_le.mp hx.1, abs_le.mp hx.2⟩
  have hZero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hm (t : ℝ) : Measurable (fun x => (t, (a x, b x))) :=
    measurable_const.prodMk (ha.prodMk hb)
  obtain ⟨C, hC⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn hF)
  obtain ⟨B, hB⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn hD)
  have hFInt : Integrable (fun x => F (0, (a x, b x))) μ :=
    (integrable_const C).mono' (hFM.comp (hm 0)).aestronglyMeasurable
      ((hPoint 0 hZero).mono fun p hp => hC (mem_image_of_mem _ hp))
  have hDifferentiates (t u v : ℝ) (hp : (t, (u, v)) ∈ K) :
      HasDerivAt (fun s => F (s, (u, v))) (D (t, (u, v))) t := by
    have ht (k : ℝ) : HasDerivAt (fun s : ℝ => 1 + s * k) k t := by
      simpa using ((hasDerivAt_id' t).mul_const k).const_add 1
    have hArea : HasDerivAt (fun s => A (s, (u, v))) (A' (t, (u, v))) t := by
      change HasDerivAt ((fun s => 1 + s * u) * (fun s => 1 + s * v)) _ t
      refine ((ht u).mul (ht v)).congr_deriv ?_
      dsimp [A']
      ring
    have hRecip := (hArea.inv (hA _ hp)).const_mul ((u - v) ^ 2)
    have hLinear := ((hasDerivAt_id' t).const_mul (2 * u * v)).const_add (u + v)
    have hBend := (((hRecip.add_const (4 * u * v)).sub
      (hLinear.const_mul (2 * c₀))).add (hArea.const_mul (c₀ ^ 2))).const_mul (κ / 2)
    have hExpanded := (hBend.add_const (κG * (u * v))).add (hArea.const_mul σ)
    have hNear : (fun s => F (s, (u, v))) =ᶠ[𝓝 t]
        (fun s => κ / 2 * ((u - v) ^ 2 * (A (s, (u, v)))⁻¹ + 4 * u * v -
          2 * c₀ * (u + v + (2 * u * v) * s) + c₀ ^ 2 * A (s, (u, v))) +
          κG * (u * v) + σ * A (s, (u, v))) := by
      have hu : Continuous (fun s : ℝ => 1 + s * u) := by fun_prop
      have hv : Continuous (fun s : ℝ => 1 + s * v) := by fun_prop
      filter_upwards [hu.continuousAt.eventually_ne (hLeft _ hp),
        hv.continuousAt.eventually_ne (hRight _ hp)] with s hsu hsv
      dsimp [F, A]
      rw [helfrich_parallel_density_expand κ κG c₀ σ u v s hsu hsv]
      simp only [div_eq_mul_inv]
      ring
    apply (hExpanded.congr_of_eventuallyEq hNear).congr_deriv
    dsimp [D]
    ring

  have hδNeg : -δ < 0 := neg_lt_zero.mpr hδ
  have hs : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds hδNeg hδ
  have hAll (t : ℝ) : AEStronglyMeasurable (fun x => F (t, (a x, b x))) μ :=
    (hFM.comp (hm t)).aestronglyMeasurable
  obtain ⟨_, hIntegral⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => F (t, (a x, b x))) (F' := fun t x => D (t, (a x, b x)))
    (bound := fun _ => B) hs (Eventually.of_forall hAll) hFInt
    (hDM.comp (hm 0)).aestronglyMeasurable
    (hCurv.mono fun x hx t ht => hB (mem_image_of_mem _
      (show (t, (a x, b x)) ∈ K from ⟨Ioo_subset_Icc_self ht, abs_le.mp hx.1, abs_le.mp hx.2⟩)))
    (integrable_const B)
    (hCurv.mono fun x hx t ht =>
      hDifferentiates t (a x) (b x) ⟨Ioo_subset_Icc_self ht, abs_le.mp hx.1, abs_le.mp hx.2⟩)
  apply hIntegral.congr_deriv
  apply integral_congr_ae
  filter_upwards [hPoint 0 hZero] with x hx
  exact (hDifferentiates 0 (a x) (b x) hx).unique
    (helfrich_parallel_density_derivative κ κG c₀ σ (a x) (b x))

end Coelestis.SoftMatter
