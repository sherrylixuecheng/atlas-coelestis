import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.ClosedForm.MasslessSpace
import PhyslibAlpha.ClassicalFieldTheory.KleinGordon.GreenOperators
import Mathlib.Tactic

/-!
# GR-09 · Exterior spatial kernel of the real scalar retarded wave solution

For a real compact smooth source on Minkowski spacetime, suppose the source
vanishes off a common compact spatial set. At observations exterior to that
set, the actual vendor real retarded wave operator is the volume integral
of the source at the exact retarded times, divided by distance and by
`4π`. Time and Euclidean spatial distance use light speed one.

The proof turns the vendor spherical Duhamel formula into a spatial volume
integral by time reflection, polar coordinates and the unit-sphere surface
measure. The exterior assumption gives ordinary integrability without
encountering the observer pole. Extension to noncompact past-compact sources,
metric stress normalization, wave-zone replacement and flux are separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open Minkowski MeasureTheory KleinGordon KleinGordon.Spacetime SpaceTime WaveEquation GreenOperator
  TopologicalSpace TimeSlice WaveEquation.Kirchhoff Sphere3 Set Function
open scoped Distributions ContDiff

namespace Coelestis.GeneralRelativity

/-- A compact real test source in the vendor time-space coordinates. -/
noncomputable def retardedWaveCoordinateSource (f : TestField 3 ℝ)
    (t : ℝ) (x : Space 3) : ℝ :=
  (f.val : SpaceTime 3 → ℝ) ((coordinates 3).symm (t, x))

private lemma exterior_inverse_distance_integrable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℝ → Space 3 → F)
    (hu : Continuous (Function.uncurry u))
    (K : Set (Space 3)) (hK : IsCompact K) (hSupport : ∀ s y, y ∉ K → u s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    Integrable (fun y => (‖y - x‖ : ℝ)⁻¹ • u (t - ‖y - x‖) y) := by
  have hDistance : Continuous (fun y : Space 3 => ‖y - x‖) :=
    (continuous_id.sub continuous_const).norm
  have hDistanceInv : ContinuousOn (fun y : Space 3 => (‖y - x‖ : ℝ)⁻¹) K :=
    hDistance.continuousOn.inv₀ (fun y hy => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (fun h => hx (h ▸ hy))))
  have hField : Continuous (fun y : Space 3 => u (t - ‖y - x‖) y) :=
    hu.comp ((continuous_const.sub hDistance).prodMk continuous_id)
  exact ((hDistanceInv.smul hField.continuousOn).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    (fun y hy => by
      change (‖y - x‖ : ℝ)⁻¹ • u (t - ‖y - x‖) y = 0
      rw [hSupport _ y hy, smul_zero])

private lemma positive_radius_time_reflection (t : ℝ) (f : ℝ → ℂ) :
    (∫ r in Ioi (0 : ℝ), f (t - r)) = ∫ s in Iic t, f s := by
  have hPre : (fun r : ℝ => t - r) ⁻¹' Iio t = Ioi 0 := by
    ext r
    change t - r < t ↔ 0 < r
    constructor <;> intro h <;> linarith
  rw [← restrict_Iio_eq_restrict_Iic, ← hPre]
  exact ((volume : Measure ℝ).measurePreserving_sub_left t).setIntegral_preimage_emb
    (Homeomorph.subLeft t).measurableEmbedding f (Iio t)

private lemma spatial_kernel_polar
    (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) (t : ℝ) (x : Space 3)
    (hInt : Integrable (fun z : Space 3 => (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z))) :
    (∫ z : Space 3, (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z)) =
      ∫ r in Ioi (0 : ℝ), r • sphericalIntegral r (slice ℂ ψ (t - r)) x := by
  let g (z : Space 3) := (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z)
  change ∫ z, g z = _
  rw [Space.integral_volume_eq_spherical 3 g]
  rw [integral_prod_symm _ (Space.integrable_spherical_of_integrable (f := g) hInt)]
  have hDim : Module.finrank ℝ (Space 3) - 1 = 2 := by rw [Space.finrank_eq_dim]
  let H (r : Ioi (0 : ℝ)) : ℂ := ∫ n : Sph, g (r.1 • n.1) ∂sphereMeasure
  change (∫ r : Ioi (0 : ℝ), H r ∂Measure.volumeIoiPow (Module.finrank ℝ (Space 3) - 1)) = _
  rw [hDim, Measure.volumeIoiPow,
    Integration.integral_withDensity_ofReal_eq_integral_smul
      (f := fun r : Ioi (0 : ℝ) => r.1 ^ 2) (by fun_prop) (fun r => sq_nonneg (r.1 : ℝ))]
  let radial (r : ℝ) : ℂ := r ^ 2 • ∫ n : Sph, g (r • n.1) ∂sphereMeasure
  change (∫ r : Ioi (0 : ℝ), radial r ∂Measure.comap Subtype.val volume) = _
  rw [integral_subtype_comap measurableSet_Ioi radial]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  change r ^ 2 • (∫ n : Sph, g (r • n.1) ∂sphereMeasure) =
    r • sphericalIntegral r (slice ℂ ψ (t - r)) x
  rw [sphericalIntegral, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun n => by
    have hn : ‖n.1‖ = 1 := by simp
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hr', hn, mul_one, slice_apply, smul_smul]
    rw [show r ^ 2 * r⁻¹ = r by field_simp [hr'.ne']]

private lemma compact_complex_spatial_kernel
    (ψ : 𝓓((⊤ : Opens (ℝ × Space 3)), ℂ)) (K : Set (Space 3)) (hK : IsCompact K)
    (hSupport : ∀ s y, y ∉ K → ψ (s, y) = 0) (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    solution ℂ ψ 0 t x =
      (1 / (4 * Real.pi) : ℝ) •
        ∫ y in K, (‖y - x‖ : ℝ)⁻¹ • ψ (t - ‖y - x‖, y) := by
  let g (y : Space 3) := (‖y - x‖ : ℝ)⁻¹ • ψ (t - ‖y - x‖, y)
  have hg : Integrable g :=
    exterior_inverse_distance_integrable (fun s y => ψ (s, y)) ψ.continuous K hK hSupport t x hx
  have hShift (z : Space 3) : g (x + z) = (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z) := by
    simp [g, show x + z - x = z by abel]
  have hShiftInt : Integrable (fun z : Space 3 => (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z)) := by
    have h := (measurePreserving_add_left (volume : Measure (Space 3)) x).integrable_comp_of_integrable hg
    have hShiftFun : (g ∘ fun z => x + z) =
        (fun z : Space 3 => (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z)) := funext hShift
    rwa [hShiftFun] at h
  have hVolume : (∫ z : Space 3, (‖z‖ : ℝ)⁻¹ • ψ (t - ‖z‖, x + z)) = ∫ y in K, g y := by
    simp_rw [← hShift]
    rw [integral_add_left_eq_self, ← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]
        simp [g, hSupport _ y hy]
  calc
    _ = ∫ s in Iic t, wavePropagator 1 (t - s) (slice ℂ ψ s) x :=
      solution_zero_mass_three ψ t x
    _ = ∫ r in Ioi (0 : ℝ), wavePropagator 1 r (slice ℂ ψ (t - r)) x := by
      symm
      simpa only [sub_sub_cancel] using
        positive_radius_time_reflection t (fun s => wavePropagator 1 (t - s) (slice ℂ ψ s) x)
    _ = (1 / (4 * Real.pi) : ℝ) •
        ∫ r in Ioi (0 : ℝ), r • sphericalIntegral r (slice ℂ ψ (t - r)) x := by
      rw [← integral_smul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r _
      simp only [wavePropagator, one_mul, ← Complex.real_smul, smul_smul]
      congr 1
      ring
    _ = _ := by rw [← spatial_kernel_polar ψ t x hShiftInt, hVolume]

private noncomputable def complexRetardedCoordinateSource (f : TestField 3 ℝ) :
    𝓓((⊤ : Opens (ℝ × Space 3)), ℂ) :=
  sourceEquiv ℂ (TestFunction.postcompCLM Complex.ofRealCLM (testFieldEquiv ℝ f))

private lemma real_retarded_eval_of_complex (f : TestField 3 ℝ) (t : ℝ) (x : Space 3) :
    ((realRetardedGreenOperator (d := 3) 0).toLinearMap f : SpaceTime 3 → ℝ)
      ((coordinates 3).symm (t, x)) =
      (solution ℂ (complexRetardedCoordinateSource f) 0 t x).re := by
  rw [← realRetardedEvaluation_apply]
  simp only [realRetardedEvaluation, ContinuousLinearMap.comp_apply, retardedEvaluation_apply,
    retardedResponse, ContinuousLinearEquiv.apply_symm_apply, Complex.reCLM_apply,
    zero_pow (show (2 : ℕ) ≠ 0 by decide), complexRetardedCoordinateSource]

/-- The Euclidean spatial kernel of the actual real retarded wave Green
operator for a compact smooth source, at an exterior observer. -/
theorem retarded_wave_spatial_kernel_exterior
    (f : TestField 3 ℝ) (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → retardedWaveCoordinateSource f s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    Integrable (fun y => retardedWaveCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖) ∧
      ((realRetardedGreenOperator (d := 3) 0).toLinearMap f : SpaceTime 3 → ℝ)
        ((coordinates 3).symm (t, x)) =
        (1 / (4 * Real.pi)) *
          ∫ y in K, retardedWaveCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖ := by
  let ψ := complexRetardedCoordinateSource f
  have hψ (s : ℝ) (y : Space 3) :
      ψ (s, y) = (retardedWaveCoordinateSource f s y : ℂ) := rfl
  have hψK (s : ℝ) (y : Space 3) (hy : y ∉ K) : ψ (s, y) = 0 := by
    rw [hψ, hSource s y hy, Complex.ofReal_zero]
  have hf : Continuous (Function.uncurry (retardedWaveCoordinateSource f)) :=
    (smoothFields_contDiff f.val).continuous.comp (coordinates 3).symm.continuous
  have hInt := exterior_inverse_distance_integrable _ hf K hK hSource t x hx
  refine ⟨?_, ?_⟩
  · simpa only [smul_eq_mul, mul_comm, div_eq_mul_inv] using hInt
  have hKernel (y : Space 3) : (‖y - x‖ : ℝ)⁻¹ • ψ (t - ‖y - x‖, y) =
      (retardedWaveCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖ : ℝ) := by
    rw [hψ, Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_inv, mul_comm]
  rw [real_retarded_eval_of_complex]
  change (solution ℂ ψ 0 t x).re = _
  rw [compact_complex_spatial_kernel ψ K hK hψK t x hx]
  simp_rw [hKernel]
  have hCast := integral_complex_ofReal (μ := (volume : Measure (Space 3)).restrict K)
    (f := fun y => retardedWaveCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖)
  rw [hCast]
  simp

end Coelestis.GeneralRelativity
