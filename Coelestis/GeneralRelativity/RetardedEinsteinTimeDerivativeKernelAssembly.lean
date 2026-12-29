import Coelestis.GeneralRelativity.RetardedEinsteinPastCompactSpatialKernelAssembly
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# GR-09 · Time derivatives of the exterior retarded wave and Einstein kernels

On flat spacetime with light speed one, for a smooth past-compact source
with common compact spatial support, differentiate the actual exterior
retarded field in observation time. The spatial integral has the same
retarded delay and inverse distance, with the native time derivative of
the source in its numerator. The scalar coefficient is `1/(4π)`. For
ordinary symmetric covariant stress with raised conservation, the native
trace-reversed metric in Lorenz gauge has coefficient `−4G` in the
implemented signature `(+,-,-,-)`.

At a fixed exterior point the distance is independent of time and
strictly positive on the source region. Joint continuity bounds the
derivative kernel on a compact time neighborhood times the compact
source region. The resulting integrable bound justifies differentiation
under the restricted volume integral. No wave-zone approximation or
radiation flux law is used.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime GreenOperator SpaceTime minkowskiMatrix realLorentzTensor
  MeasureTheory Set Filter
open scoped ContDiff Topology

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "wave" => equation (d := 3) (V := ℝ) 0
local notation "rel" => causalRelation 3
local notation "localize" => Minkowski.smoothPastLocalization wave
local notation "green" => realRetardedGreenOperator (d := 3) 0

private lemma retarded_slice_deriv {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (s a : ℝ) (y : Space 3) :
    HasDerivAt (fun t => f ((coordinates 3).symm (t - a, y)))
      (∂_ (Sum.inl 0) f ((coordinates 3).symm (s - a, y))) s := by
  let e := (coordinates 3).symm
  let p := e (s - a, y)
  have hLine : HasDerivAt (fun t : ℝ => (t - a, y)) (1, 0) s :=
    ((hasDerivAt_id' s).sub_const a).prodMk (hasDerivAt_const s y)
  have hPoint := e.hasFDerivAt.comp_hasDerivAt s hLine
  have h := (hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt s hPoint
  have hTime : e (1, 0) = Lorentz.Vector.basis (Sum.inl 0) := by
    change (coordinates 3).symm (1, 0) = _
    rw [← coordinates_basis_time, ContinuousLinearEquiv.symm_apply_apply]
  change HasDerivAt (f ∘ (e ∘ fun t : ℝ => (t - a, y))) (fderiv ℝ f p (Lorentz.Vector.basis (Sum.inl 0))) s
  rw [← hTime]
  exact h

private lemma retarded_integrand_continuousOn {f : X → ℝ} (hf : Continuous f)
    (K : Set (Space 3)) {x : Space 3} (hx : x ∉ K) :
    ContinuousOn (fun z : ℝ × Space 3 => f ((coordinates 3).symm (z.1 - ‖z.2 - x‖, z.2)) /
      ‖z.2 - x‖) (univ ×ˢ K) := by
  have hD : Continuous (fun z : ℝ × Space 3 => ‖z.2 - x‖) :=
    (continuous_snd.sub continuous_const).norm
  have hF : Continuous (fun z : ℝ × Space 3 =>
      f ((coordinates 3).symm (z.1 - ‖z.2 - x‖, z.2))) :=
    hf.comp ((coordinates 3).symm.continuous.comp ((continuous_fst.sub hD).prodMk continuous_snd))
  apply hF.continuousOn.div hD.continuousOn
  intro z hz
  have hzK : z.2 ∈ K := hz.2
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hx (h ▸ hzK)))

private lemma integral_compact_parameter_hasDerivAt
    (F F' : ℝ → Space 3 → ℝ) (K : Set (Space 3)) (hK : IsCompact K) (t : ℝ)
    (hFJoint : ContinuousOn (Function.uncurry F) (univ ×ˢ K))
    (hF'Joint : ContinuousOn (Function.uncurry F') (univ ×ˢ K))
    (hPoint : ∀ s y, HasDerivAt (fun v => F v y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y in K, F s y) (∫ y in K, F' t y) t := by
  let μ : Measure (Space 3) := volume.restrict K
  have hMaps (s : ℝ) : MapsTo (fun y : Space 3 => (s, y)) K (univ ×ˢ K) :=
    fun _ hy => ⟨mem_univ _, hy⟩
  have hF (s : ℝ) : ContinuousOn (F s) K :=
    hFJoint.comp (Continuous.prodMk_right s).continuousOn (hMaps s)
  have hF' (s : ℝ) : ContinuousOn (F' s) K :=
    hF'Joint.comp (Continuous.prodMk_right s).continuousOn (hMaps s)
  have hRestrict : ContinuousOn (Function.uncurry F') (Metric.closedBall t 1 ×ˢ K) :=
    hF'Joint.mono (fun z hz => ⟨Set.mem_univ z.1, hz.2⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hRestrict
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hBound : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t 1, ‖F' s y‖ ≤ C :=
    (ae_restrict_mem (μ := volume) hKmeas).mono
      fun y hy s hs => hC (s, y) ⟨Metric.ball_subset_closedBall hs, hy⟩
  have hCInt : Integrable (fun _ : Space 3 => C) μ :=
    integrableOn_const hK.measure_lt_top.ne
  have hFMeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) μ :=
    Eventually.of_forall fun s => (hF s).aestronglyMeasurable hKmeas
  have hFInt : Integrable (F t) μ := (hF t).integrableOn_compact hK
  have hF'Meas : AEStronglyMeasurable (F' t) μ := (hF' t).aestronglyMeasurable hKmeas
  have hPointAE : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball t 1, HasDerivAt (fun v => F v y) (F' s y) s :=
    ae_of_all _ fun y s _ => hPoint s y
  have hOut := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (s := Metric.ball t 1) (x₀ := t) (Metric.ball_mem_nhds t one_pos)
    hFMeas hFInt hF'Meas hBound hCInt hPointAE
  exact hOut.2

private lemma integral_retarded_kernel_hasDerivAt {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (K : Set (Space 3)) (hK : IsCompact K) (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    HasDerivAt
      (fun s => ∫ y in K, f ((coordinates 3).symm (s - ‖y - x‖, y)) / ‖y - x‖)
      (∫ y in K, ∂_ (Sum.inl 0) f ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) t := by
  let F (s : ℝ) (y : Space 3) := f ((coordinates 3).symm (s - ‖y - x‖, y)) / ‖y - x‖
  let F' (s : ℝ) (y : Space 3) :=
    ∂_ (Sum.inl 0) f ((coordinates 3).symm (s - ‖y - x‖, y)) / ‖y - x‖
  have hfTime : Continuous (∂_ (Sum.inl 0) f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hFJoint : ContinuousOn (Function.uncurry F) (univ ×ˢ K) :=
    retarded_integrand_continuousOn hf.continuous K hx
  have hF'Joint : ContinuousOn (Function.uncurry F') (univ ×ˢ K) :=
    retarded_integrand_continuousOn hfTime K hx
  have hPoint (s : ℝ) (y : Space 3) : HasDerivAt (fun v => F v y) (F' s y) s :=
    (retarded_slice_deriv hf s ‖y - x‖ y).div_const ‖y - x‖
  exact integral_compact_parameter_hasDerivAt F F' K hK t hFJoint hF'Joint hPoint

/-- The time derivative of the actual scalar retarded extension at an
exterior point is the retarded integral of the source time derivative. -/
theorem retarded_wave_pastCompact_spatial_kernel_hasDerivAt
    (f : (wave).pastCompactFields rel) (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → retardedPastCompactCoordinateSource f s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    HasDerivAt
      (fun s => ((localize).retardedSection green f : X → ℝ) ((coordinates 3).symm (s, x)))
      ((1 / (4 * Real.pi)) * ∫ y in K, ∂_ (Sum.inl 0) (f.val : X → ℝ)
        ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) t
 := by
  have hValue : (fun s => ((localize).retardedSection green f : X → ℝ)
      ((coordinates 3).symm (s, x))) =
      fun s => (1 / (4 * Real.pi)) * ∫ y in K,
        (f.val : X → ℝ) ((coordinates 3).symm (s - ‖y - x‖, y)) / ‖y - x‖ :=
    funext fun s => (retarded_wave_pastCompact_spatial_kernel_exterior f K hK hSource s x hx).2
  rw [hValue]
  exact (integral_retarded_kernel_hasDerivAt (smoothFields_contDiff f.val) K hK t x hx).const_mul _

/-- Observation-time differentiation of the actual native trace-reversed
metric uses the time derivative of the ordinary covariant stress. -/
theorem retarded_linearizedEinstein_spatial_kernel_hasDerivAt
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun x => P.hComp x i j)) ∧
      (∀ i j, ContDiff ℝ ∞ (fun x => P.traceReversed.hComp x i j)) ∧
      (∀ i j, tsupport (fun x => P.traceReversed.hComp x i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ x j, IsLorenzGauge P x j) ∧
      (∀ x i j, minkowskiDalembertian (fun y => P.traceReversed.hComp y i j) x =
        (-16 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      (∀ x i j, linearizedEinstein P x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) ∧
      (∀ t x, x ∉ K → ∀ i j,
        HasDerivAt
          (fun s => P.traceReversed.hComp ((coordinates 3).symm (s, x)) i j)
          ((-4 * G) * ∫ y in K, ∂_ (Sum.inl 0) (linearizedStressComponent T i j)
            ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) t) ∧
      ∀ Q : MetricPerturbation 3,
        (∀ i j, ContDiff ℝ ∞ (fun x => Q.traceReversed.hComp x i j)) →
        (∀ i j, (causalRelation 3).IsPastCompact (tsupport (fun x => Q.traceReversed.hComp x i j))) →
        (∀ x j, IsLorenzGauge Q x j) →
        (∀ x i j, linearizedEinstein Q x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) →
        Q = P
 := by
  obtain ⟨P, hSmoothP, hSmoothBar, hCausal, hGauge, hWave, hEinstein, hKernel, hUnique⟩ :=
    retarded_linearizedEinstein_pastCompact_spatial_kernel_exterior G T hSmooth hSymm hPast
      hConserved K hK hSource
  refine ⟨P, hSmoothP, hSmoothBar, hCausal, hGauge, hWave, hEinstein, ?_, hUnique⟩
  intro t x hx i j
  have hValue : (fun s => P.traceReversed.hComp ((coordinates 3).symm (s, x)) i j) =
      fun s => (-4 * G) * ∫ y in K, linearizedStressComponent T i j
        ((coordinates 3).symm (s - ‖y - x‖, y)) / ‖y - x‖ :=
    funext fun s => (hKernel s x hx i j).2
  rw [hValue]
  exact (integral_retarded_kernel_hasDerivAt (hSmooth i j) K hK t x hx).const_mul _

end Coelestis.GeneralRelativity
