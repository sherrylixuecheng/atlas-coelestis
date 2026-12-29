import Coelestis.Microstructure.AllenCahnRadialAnnulusForcing
import PDE.Analysis.Fourier.SineSeries.IntervalLp

/-!
# MK-14 · The clipped radial source on interval `L²` classes

An interval coordinate `y` in the unit interval represents the
positive physical radius `a + (b-a)y`. The pointwise clipped radial
forcing gives a uniquely determined operator on real interval `L²`
classes. Its global Lipschitz constant is the explicit scalar
constant already established for the clipped forcing. The construction
uses a compact bound for the zero-state source and domination by its
linear growth bound.

This is the actual radial forcing on the positive interval. The
bounded odd reflection into the Fourier representation and the
classical regularity of its mild solution are separate steps.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal

namespace Coelestis.Microstructure

/-- Real `L²` classes on the positive normalized interval. -/
noncomputable abbrev AllenCahnRealIntervalL2 := Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) 1))

private theorem clipped_source_continuous_along_radius (ε m M : ℝ) (f r : ℝ → ℝ)
    (hr : Continuous r) (hPos : ∀ y, 0 < r y)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f))) :
    Continuous (fun p : ℝ × ℝ => allenCahnAnnulusClippedSource ε m M f (r p.1) p.2) := by
  let w := fun y : ℝ => r y ^ (-m / 2)
  let c := fun p : ℝ × ℝ => max (-M) (min M (f (r p.1) + w p.1 * p.2))
  have hw : Continuous w := hr.rpow_const (fun y => Or.inl (hPos y).ne')
  have hwPos (y : ℝ) : 0 < w y := Real.rpow_pos_of_pos (hPos y) _
  have hC : Continuous c :=
    continuous_const.max (continuous_const.min (((hf.comp hr).comp continuous_fst).add
      ((hw.comp continuous_fst).mul continuous_snd)))
  have hDrift : Continuous (fun y => m / r y) :=
    continuous_const.div hr (fun y => (hPos y).ne')
  have hPotential : Continuous (fun y => m * (2 - m) / (4 * r y ^ 2)) :=
    continuous_const.div (continuous_const.mul (hr.pow 2))
      (fun y => (show 0 < (4 : ℝ) * r y ^ 2 by
        have h := hPos y
        positivity).ne')
  have hBackground : Continuous (fun y => deriv (deriv f) (r y) + m / r y * deriv f (r y)) :=
    (hfSecond.comp hr).add (hDrift.mul (hfFirst.comp hr))
  change Continuous (fun p : ℝ × ℝ => m * (2 - m) / (4 * r p.1 ^ 2) * p.2 +
    (deriv (deriv f) (r p.1) + m / r p.1 * deriv f (r p.1) +
      1 / ε ^ 2 * (c p - c p ^ 3)) / w p.1)
  exact ((hPotential.comp continuous_fst).mul continuous_snd).add
    (((hBackground.comp continuous_fst).add (continuous_const.mul (hC.sub (hC.pow 3)))).div
      (hw.comp continuous_fst) (fun p => (hwPos p.1).ne'))

set_option maxHeartbeats 1000000 in
private theorem real_interval_l2_force_map (F : ℝ → ℝ → ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (L : ℝ) (hL : 0 ≤ L)
    (hScalar : ∀ y z z', |F y z - F y z'| ≤ L * |z - z'|)
    (hGrowth : ∀ y z, |F y z| ≤ |F y 0| + L * |z|) :
    ∃ N : AllenCahnRealIntervalL2 → AllenCahnRealIntervalL2,
      LipschitzWith L.toNNReal N ∧
      ∀ v, N v =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun y => F y (v y) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hBaseContinuous : Continuous (fun y => F y 0) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hBase : MemLp (fun y => F y 0) 2 μ :=
    memLp_interval_of_continuousOn hBaseContinuous.continuousOn 2
  have hMem (v : AllenCahnRealIntervalL2) : MemLp (fun y => F y (v y)) 2 μ := by
    have hV : AEStronglyMeasurable (fun y => v y) μ := (Lp.memLp v).aestronglyMeasurable
    have hPair : AEStronglyMeasurable (fun y : ℝ => (y, v y)) μ :=
      aestronglyMeasurable_id.prodMk hV
    have hMeas : AEStronglyMeasurable (fun y => F y (v y)) μ :=
      hF.comp_aestronglyMeasurable hPair
    apply (hBase.norm.add ((Lp.memLp v).norm.const_mul L)).mono' hMeas
    filter_upwards with y
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hGrowth y (v y)
  let N (v : AllenCahnRealIntervalL2) : AllenCahnRealIntervalL2 :=
    (hMem v).toLp (fun y => F y (v y))
  have hAE (v : AllenCahnRealIntervalL2) : N v =ᵐ[μ] fun y => F y (v y) :=
    (hMem v).coeFn_toLp
  have hNLip : LipschitzWith L.toNNReal N := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simp only [dist_eq_norm, Real.coe_toNNReal _ hL]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hAE v, hAE w, Lp.coeFn_sub (N v) (N w), Lp.coeFn_sub v w] with y hv hw hNW hVW
    simpa only [hNW, hVW, Pi.sub_apply, hv, hw, Real.norm_eq_abs] using
      hScalar y (v y) (w y)
  exact ⟨N, hNLip, hAE⟩

set_option maxHeartbeats 1000000 in
/-- The clipped radial source induces one Lipschitz operator on real
interval equivalence classes under the affine spatial coordinate. -/
theorem allenCahn_annulus_realL2_source_exists_unique (ε m M a b : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hM : 0 ≤ M) (hε : 0 < ε)
    (hf : Continuous f) (hfFirst : Continuous (deriv f)) (hfSecond : Continuous (deriv (deriv f))) :
    let L := |m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2
    ∃! N : AllenCahnRealIntervalL2 → AllenCahnRealIntervalL2,
      LipschitzWith L.toNNReal N ∧
      ∀ v, N v =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun y =>
        allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y) (v y) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let r := fun y : ℝ => a + (b - a) * max 0 (min 1 y)
  let F := fun y z : ℝ => allenCahnAnnulusClippedSource ε m M f (r y) z
  let L := |m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2
  have hRad (y : ℝ) : a ≤ r y := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hab) (le_max_left _ _))
  have hAffine (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) : r y = a + (b - a) * y := by
    simp only [r, min_eq_right hy.2, max_eq_right hy.1.le]
  have hMin : Continuous (fun y : ℝ => min (1 : ℝ) y) :=
    (show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const).min
      (show Continuous (fun y : ℝ => y) from continuous_id)
  have hMax : Continuous (fun y : ℝ => max (0 : ℝ) (min 1 y)) :=
    (show Continuous (fun _ : ℝ => (0 : ℝ)) from continuous_const).max hMin
  have hWidth : Continuous (fun _ : ℝ => b - a) := continuous_const
  have hr : Continuous r := (show Continuous (fun _ : ℝ => a) from continuous_const).add (hWidth.mul hMax)
  have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) :=
    clipped_source_continuous_along_radius ε m M f r hr (fun y => ha.trans_le (hRad y))
      hf hfFirst hfSecond
  have hL : 0 ≤ L := by
    unfold L
    have hMax : 0 ≤ max 1 (3 * M ^ 2 - 1) :=
      (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
    positivity
  obtain ⟨hScalar, hGrowth⟩ := allenCahn_annulus_clipped_source_bounds ε m M a f ha hM hε
  obtain ⟨N, hNLip, hAE⟩ := real_interval_l2_force_map F hF L hL
    (fun y => hScalar (r y) (hRad y)) (fun y => hGrowth (r y) (hRad y))
  have hN (v : AllenCahnRealIntervalL2) :
      N v =ᵐ[μ] fun y => allenCahnAnnulusClippedSource ε m M f (a + (b - a) * y) (v y) := by
    filter_upwards [hAE v, ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy hIy
    simpa only [F, hAffine y hIy] using hy
  refine ⟨N, ⟨hNLip, hN⟩, ?_⟩
  intro K hK
  funext v
  apply Lp.ext
  exact (hK.2 v).trans (hN v).symm

end Coelestis.Microstructure
