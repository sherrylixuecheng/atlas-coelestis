import LiebThirring.Analysis.FundamentalSolutionIntegrability
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# EA-14 · Moving Newtonian derivatives onto compact densities

For a locally Lipschitz compactly supported density in Euclidean three-space,
an almost everywhere directional derivative of the density gives the
corresponding derivative of its inverse-distance potential. Translation
moves the parameter to the density. On a fixed ball containing all nearby
translated supports, the Lipschitz bound times the inverse distance gives
an integrable majorant. This supplies the density derivative step in the
weighted potential construction for the ellipsoidal inclusion of Eshelby
(1957), DOI 10.1098/rspa.1957.0133. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set
open scoped Topology

namespace Coelestis.Elasticity

set_option maxHeartbeats 650000 in
/-- Differentiate an inverse-distance potential by translating its compact density. -/
theorem eshelby_newtonian_density_hasDerivAt (f g : Position → ℝ)
    (hf : LocallyLipschitz f) (hfc : HasCompactSupport f)
    (hg : Measurable g) (hgc : HasCompactSupport g) (x v : Position)
    (hD : ∀ᵐ y ∂(volume : Measure Position), HasDerivAt (fun t : ℝ => f (y + t • v)) (g y) 0) :
    HasDerivAt (fun t : ℝ => ∫ y, f y * ‖x + t • v - y‖⁻¹)
      (∫ y, g y * ‖x - y‖⁻¹) 0 := by
  obtain ⟨R₀, hR₀⟩ := (IsCompact.union hfc hgc).isBounded.exists_norm_le
  let R := ‖x‖ + ‖v‖ + R₀ + 1
  let B : Set Position := ball 0 R
  let μ : Measure Position := volume.restrict B
  let A : Set Position := closedBall 0 (‖x‖ + ‖v‖ + R)
  let k (z : Position) := ‖z‖⁻¹
  let F (t : ℝ) (z : Position) := k z * f (x + t • v - z)
  let G (z : Position) := k z * g (x - z)
  have hK : Integrable k μ := by
    change IntegrableOn k (ball 0 R)
    simpa only [k, sub_zero] using integrableOn_inv_norm_sub_ball 0 R
  have hNorm (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) : ‖t • v‖ ≤ ‖v‖ := by
    have ht' : ‖t‖ ≤ 1 := (by simpa only [mem_ball, dist_zero_right] using ht : ‖t‖ < 1).le
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ht'
  have hA (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) (z : Position) (hz : z ∈ B) :
      x + t • v - z ∈ A := by
    have hz' : ‖z‖ ≤ R := (by simpa only [B, mem_ball, dist_zero_right] using hz : ‖z‖ < R).le
    unfold A
    rw [mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add_right (hNorm t ht) _)) hz')
  have hAK : IsCompact A := isCompact_closedBall _ _
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hAK hf.locallyLipschitzOn
  obtain ⟨C, hC⟩ := hAK.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hkMeas : Measurable k := continuous_norm.measurable.inv
  have hFMeas (t : ℝ) : Measurable (F t) :=
    hkMeas.mul (hf.continuous.measurable.comp (measurable_const.sub measurable_id))
  have hGMeas : Measurable G :=
    hkMeas.mul (hg.comp (measurable_const.sub measurable_id))
  have hFI : Integrable (F 0) μ := by
    refine (hK.const_mul C).mono' (hFMeas 0).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Position)) measurableSet_ball] with z hz
    have hk : 0 ≤ k z := inv_nonneg.mpr (norm_nonneg _)
    change ‖k z * f (x + (0 : ℝ) • v - z)‖ ≤ C * k z
    rw [norm_mul, Real.norm_of_nonneg hk, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _ (hA 0 (mem_ball_self zero_lt_one) z hz)) hk
  have hBound : Integrable (fun z => k z * ((L : ℝ) * ‖v‖)) μ :=
    hK.mul_const _
  have hDiff : ∀ᵐ z ∂μ, HasDerivAt (fun t : ℝ => F t z) (G z) 0 := by
    have hPreserving := (volume : Measure Position).measurePreserving_sub_left x
    have hTranslated := hPreserving.quasiMeasurePreserving.ae hD
    apply ae_restrict_of_ae
    filter_upwards [hTranslated] with z hz
    simpa only [F, G, add_sub_right_comm] using hz.const_mul (k z)
  have hFLip : ∀ᵐ z ∂μ, LipschitzOnWith (Real.nnabs (k z * ((L : ℝ) * ‖v‖)))
      (fun t => F t z) (ball 0 1) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Position)) measurableSet_ball] with z hz
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    have hk : 0 ≤ k z := inv_nonneg.mpr (norm_nonneg _)
    have hDist : dist (x + s • v - z) (x + t • v - z) = ‖v‖ * dist s t := by
      rw [dist_eq_norm, dist_eq_norm, show x + s • v - z - (x + t • v - z) = (s - t) • v by
        rw [sub_smul]; abel]
      rw [norm_smul, mul_comm]
    change ‖k z * f (x + s • v - z) - k z * f (x + t • v - z)‖ ≤
      (Real.nnabs (k z * ((L : ℝ) * ‖v‖)) : ℝ) * ‖s - t‖
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hk, Real.coe_nnabs, abs_of_nonneg (by positivity)]
    have hL' := hL.dist_le_mul _ (hA s hs z hz) _ (hA t ht z hz)
    rw [hDist] at hL'
    simp only [dist_eq_norm] at hL'
    calc
      _ ≤ k z * ((L : ℝ) * (‖v‖ * ‖s - t‖)) := mul_le_mul_of_nonneg_left hL' hk
      _ = _ := by ring
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_lip (ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t => (hFMeas t).aestronglyMeasurable) hFI hGMeas.aestronglyMeasurable
    hFLip hBound hDiff).2
  have hOutside (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) (z : Position) (hz : z ∉ B) :
      x + t • v - z ∉ tsupport f ∪ tsupport g := by
    intro h
    have hzBound : R ≤ ‖z‖ := le_of_not_gt (by simpa only [B, mem_ball, dist_zero_right] using hz)
    have hZ : ‖z‖ ≤ ‖x‖ + ‖v‖ + R₀ := by
      calc
        ‖z‖ = ‖x + t • v - (x + t • v - z)‖ := by rw [sub_sub_self]
        _ ≤ ‖x + t • v‖ + ‖x + t • v - z‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add_right (hNorm t ht) _)) (hR₀ _ h)
    unfold R at hzBound
    linarith
  have hFint (t : ℝ) (ht : t ∈ ball (0 : ℝ) 1) :
      (∫ z, F t z ∂μ) = ∫ z, f z * ‖x + t • v - z‖⁻¹ := by
    calc
      _ = ∫ z, F t z := setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have h : f (x + t • v - z) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hz' => hOutside t ht z hz (Or.inl hz'))
        simp [F, h]
      _ = ∫ z, f (x + t • v - z) * ‖x + t • v - (x + t • v - z)‖⁻¹ := by
        simp only [F, k, sub_sub_self, mul_comm]
      _ = _ := integral_sub_left_eq_self (fun z : Position => f z * ‖x + t • v - z‖⁻¹)
        (volume : Measure Position) (x + t • v)
  have hGint : (∫ z, G z ∂μ) = ∫ z, g z * ‖x - z‖⁻¹ := by
    calc
      _ = ∫ z, G z := setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have hn : x - z ∉ tsupport g := by
          intro hz'
          have hMem : x - z ∈ tsupport f ∪ tsupport g := Or.inr hz'
          exact hOutside 0 (mem_ball_self zero_lt_one) z hz (by simpa only [zero_smul, add_zero] using hMem)
        simp [G, image_eq_zero_of_notMem_tsupport hn]
      _ = ∫ z, g (x - z) * ‖x - (x - z)‖⁻¹ := by
        simp only [G, k, sub_sub_self, mul_comm]
      _ = _ := integral_sub_left_eq_self (fun z : Position => g z * ‖x - z‖⁻¹)
        (volume : Measure Position) x
  rw [hGint] at hInt
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball (0 : ℝ) 1 := ball_mem_nhds _ zero_lt_one
  exact hInt.congr_of_eventuallyEq (hNear.mono fun t ht => (hFint t ht).symm)

end Coelestis.Elasticity
