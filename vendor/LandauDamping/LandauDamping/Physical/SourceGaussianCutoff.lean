import LandauDamping.Book.Independent.SourceDerivativeBounds
import AnalysisBase.HarmonicAnalysis.GaussProfile

/-!
# Gaussian velocity cutoff of an independent source datum

The all-order frequency moments of a source datum make its Euclidean physical realization a
temperate multiplier. Multiplication by the velocity Gaussian therefore gives a Schwartz velocity
fibre at every position, with no additional source moments or decay hypotheses.
-/

namespace LandauDamping.IndepMV

open Geometry
open Filter
open scoped ContDiff SchwartzMap Topology

noncomputable section

variable {d m : ℕ} {lam s : ℝ}
variable {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
variable {a : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The source on the canonical Euclidean chart for its position coordinates. -/
def sourceEuclideanChart
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℂ :=
  u (fun i => z.1 i) z.2

/-- All derivatives being uniformly bounded is, in particular, temperate growth. -/
theorem SourceDatum.hasTemperateGrowth_sourceEuclideanChart
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s) :
    Function.HasTemperateGrowth (sourceEuclideanChart u) := by
  obtain ⟨_, hb⟩ := D.contDiff_bounded hlam hs
  refine ⟨?_, fun n => ?_⟩
  · unfold sourceEuclideanChart
    let A : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
        ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
    have hA : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ((fun i => z.1 i), z.2)) = A := by
      funext z
      ext i <;> rfl
    change ContDiff ℝ ∞ (Function.uncurry u ∘
      fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ((fun i => z.1 i), z.2))
    rw [hA]
    exact D.smooth.comp A.contDiff
  · obtain ⟨C, _, hC⟩ := hb n
    exact ⟨0, C, fun z => by simpa [sourceEuclideanChart] using! hC z⟩

/-- Uniform derivative bounds transported from the Euclidean chart to the physical `X × v`
carrier. The coordinate equivalence contributes only its fixed operator norm. -/
theorem SourceDatum.exists_uniform_raw_derivative_bound
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ r (Function.uncurry u) p‖ ≤ C := by
  obtain ⟨_, hb⟩ := D.contDiff_bounded hlam hs
  obtain ⟨C, hC0, hC⟩ := hb r
  let B : ((Fin d → ℝ) × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨C * ‖B‖ ^ r, mul_nonneg hC0 (pow_nonneg (norm_nonneg _) _), fun p => ?_⟩
  have hchart := D.hasTemperateGrowth_sourceEuclideanChart hlam hs |>.1
  have hfun : Function.uncurry u = sourceEuclideanChart u ∘ B := by
    funext q
    rfl
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right B
    (hchart.of_le (by exact_mod_cast le_top)) p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC (B p)) (pow_nonneg (norm_nonneg _) _)

/-- At a fixed position, the velocity fibre of the source has temperate growth. -/
theorem SourceDatum.hasTemperateGrowth_velocityFibre
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun v : EuclideanSpace ℝ (Fin d) => u (fun i => x i) v) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod
      (ContinuousLinearMap.id ℝ _)
  have hemb : Function.HasTemperateGrowth
      (fun v : EuclideanSpace ℝ (Fin d) => (x, v)) := by
    have h := L.hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const
        (E := EuclideanSpace ℝ (Fin d)) (x, (0 : EuclideanSpace ℝ (Fin d))))
    have heq : (fun v : EuclideanSpace ℝ (Fin d) => (x, v)) =
        fun v => L v + (x, (0 : EuclideanSpace ℝ (Fin d))) := by
      funext v
      simp [L]
    rw [heq]
    exact h
  simpa only [sourceEuclideanChart, Function.comp_apply] using!
    (D.hasTemperateGrowth_sourceEuclideanChart hlam hs).comp hemb

/-- Multiply the source by the unnormalized velocity Gaussian multiplier of width `tau`. -/
def sourceGaussianCutoff (tau : ℝ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((Real.exp (-tau * ‖v‖ ^ 2) : ℝ) : ℂ) * u x v

/-- The Gaussian-cutoff source has a Schwartz velocity fibre at every Euclidean position. -/
def SourceDatum.gaussianCutoffFibreSchwartz
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    (tau : ℝ) (htau : 0 < tau) (x : EuclideanSpace ℝ (Fin d)) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ).flip
    (D.hasTemperateGrowth_velocityFibre hlam hs x)
    (CylinderFourier.gaussSchwartzC d tau htau)

@[simp] theorem SourceDatum.gaussianCutoffFibreSchwartz_apply
    (D : SourceDatum m lam s u a) (hlam : 0 < lam) (hs : 0 < s)
    (tau : ℝ) (htau : 0 < tau) (x v : EuclideanSpace ℝ (Fin d)) :
    D.gaussianCutoffFibreSchwartz hlam hs tau htau x v =
      sourceGaussianCutoff tau u (fun i => x i) v := by
  rw [SourceDatum.gaussianCutoffFibreSchwartz,
    SchwartzMap.bilinLeftCLM_apply]
  change u (fun i => x i) v * CylinderFourier.gaussSchwartzC d tau htau v = _
  rw [CylinderFourier.gaussSchwartzC_apply]
  simp only [sourceGaussianCutoff]
  ring

/-- Gaussian velocity cutoff preserves the source's exact `2π` position periodicity. -/
theorem SourceDatum.periodic_sourceGaussianCutoff
    (D : SourceDatum m lam s u a) (tau : ℝ) :
    Periodic2Pi (sourceGaussianCutoff tau u) := by
  intro i x w
  simp only [sourceGaussianCutoff]
  rw [D.periodic i x w]

/-- The Gaussian multiplier tends pointwise to one as its width tends to zero. -/
theorem tendsto_sourceGaussianCutoff_zero (x : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun tau : ℝ => sourceGaussianCutoff tau u x v) (𝓝 0) (𝓝 (u x v)) := by
  have hc : Continuous (fun tau : ℝ => sourceGaussianCutoff tau u x v) := by
    unfold sourceGaussianCutoff
    fun_prop
  have hca : Tendsto (fun tau : ℝ => sourceGaussianCutoff tau u x v) (𝓝 0)
      (𝓝 (sourceGaussianCutoff 0 u x v)) := hc.continuousAt
  simpa only [sourceGaussianCutoff, neg_zero, zero_mul, Real.exp_zero,
    Complex.ofReal_one, one_mul] using hca

/-- At nonnegative width the cutoff never increases the pointwise norm. -/
theorem norm_sourceGaussianCutoff_le (tau : ℝ) (htau : 0 ≤ tau)
    (x : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖sourceGaussianCutoff tau u x v‖ ≤ ‖u x v‖ := by
  rw [sourceGaussianCutoff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]
  nth_rewrite 2 [← one_mul ‖u x v‖]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr htau) (sq_nonneg ‖v‖))) (norm_nonneg _)

end

end LandauDamping.IndepMV
