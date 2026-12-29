import Coelestis.GeneralRelativity.RetardedLinearizedEinsteinAssembly
import Coelestis.GeneralRelativity.RetardedWaveSpatialKernelAssembly

/-!
# GR-09 · Exterior retarded wave and Einstein kernels for past-compact sources

In flat spacetime with light speed one, let the smooth past-compact source
have support in a common compact spatial set. At each exterior event, the
actual scalar retarded Green extension is given by the exact spatial
retardation kernel with coefficient `1/(4π)`. The unscaled kernel is
integrable. For an ordinary smooth symmetric covariant stress satisfying
raised conservation, the native retarded Einstein trace reversal obeys
the same component formula with coefficient `−4G`, in the implemented
signature `(+,-,-,-)`.

A single observation-adapted compact truncation agrees with the original
source on every sampled predecessor because the sampling map lies on
the past light cone. This allows the compact scalar result to be used at
the chosen event. Native smooth past-compact wave uniqueness identifies
the component solutions. The theorem keeps the exterior restriction;
the interior pole, far-zone replacement and radiation flux remain separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime GreenOperator WaveEquation SpaceTime minkowskiMatrix
  TensorSpecies Tensor realLorentzTensor MeasureTheory
open scoped ContDiff

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "wave" => equation (d := 3) (V := ℝ) 0
local notation "rel" => causalRelation 3
local notation "localize" => Minkowski.smoothPastLocalization wave
local notation "green" => realRetardedGreenOperator (d := 3) 0

/-- The underlying smooth past-compact source in native time-space coordinates. -/
noncomputable def retardedPastCompactCoordinateSource (f : (wave).pastCompactFields rel)
    (t : ℝ) (x : Space 3) : ℝ :=
  (f.val : X → ℝ) ((coordinates 3).symm (t, x))

/-- Evaluation of the actual smooth past-compact retarded scalar extension
by the whole untruncated spatial source at an exterior observation event. -/
theorem retarded_wave_pastCompact_spatial_kernel_exterior
    (f : (wave).pastCompactFields rel) (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → retardedPastCompactCoordinateSource f s y = 0)
    (t : ℝ) (x : Space 3) (hx : x ∉ K) :
    Integrable (fun y => retardedPastCompactCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖) ∧
      ((localize).retardedSection green f : X → ℝ) ((coordinates 3).symm (t, x)) =
        (1 / (4 * Real.pi)) * ∫ y in K,
          retardedPastCompactCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖ := by
  let p : X := (coordinates 3).symm (t, x)
  let a : TestField 3 ℝ := (localize).sourceAt f p
  have hOriginalSupport :
      tsupport (f.val : X → ℝ) ⊆ (fun q : X => (coordinates 3 q).2) ⁻¹' K := by
    apply closure_minimal _ (hK.isClosed.preimage (continuous_snd.comp (coordinates 3).continuous))
    intro q hq
    by_contra hqK
    exact hq (by
      have hOff := hSource (coordinates 3 q).1 (coordinates 3 q).2 hqK
      change (f.val : X → ℝ) ((coordinates 3).symm (coordinates 3 q)) = 0 at hOff
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hOff)
  have hSupport : tsupport (a.val : X → ℝ) ⊆ tsupport (f.val : X → ℝ) :=
    (localize).truncate_support f ((localize).bound p) ((localize).bound_compact p)
  have hOff (s : ℝ) (y : Space 3) (hy : y ∉ K) : retardedWaveCoordinateSource a s y = 0 := by
    change (a.val : X → ℝ) ((coordinates 3).symm (s, y)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hMem := hOriginalSupport (hSupport h)
    change (coordinates 3 ((coordinates 3).symm (s, y))).2 ∈ K at hMem
    rw [ContinuousLinearEquiv.apply_symm_apply] at hMem
    exact hy hMem
  have hSample (y : Space 3) :
      retardedWaveCoordinateSource a (t - ‖y - x‖) y =
        retardedPastCompactCoordinateSource f (t - ‖y - x‖) y := by
    let q : X := (coordinates 3).symm (t - ‖y - x‖, y)
    have hPre : (rel).Precedes q p := by
      apply (precedes_iff_coordinates q p).2
      simp only [q, p, ContinuousLinearEquiv.apply_symm_apply, norm_sub_rev x y]
      linarith
    exact ((localize).sourceAt_agrees f p ((localize).predecessor_mem_past_bound hPre)).eq_of_nhds
  obtain ⟨hInt, hValue⟩ := retarded_wave_spatial_kernel_exterior a K hK hOff t x hx
  change Integrable
    (fun y : Space 3 => retardedPastCompactCoordinateSource f (t - ‖y - x‖) y / ‖y - x‖)
    (volume : Measure (Space 3)) ∧ ((green).toLinearMap a : X → ℝ) p = _
  simp only [hSample] at hInt hValue
  exact ⟨hInt, hValue⟩

private lemma native_massless_operator (u : smoothFields 3 ℝ) :
    minkowskiDalembertian (u : X → ℝ) =
      (KleinGordon.Spacetime.operator 0 u : X → ℝ) := by
  have hOp : KleinGordon.Spacetime.operator 0 u = smoothWaveOperator u := by
    simp [KleinGordon.Spacetime.operator]
  rw [hOp, smoothWaveOperator_coe]
  funext x
  rw [minkowskiDalembertian_def]
  simp_rw [GeneralRelativity.Metrics.Conformal.ginvComp_minkowski]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    simp [minkowskiMatrix.off_diag_zero hji.symm]
  · simp

/-- The actual retarded metric for a past-compact conserved stress has the exterior
spatial Green representation in each native covariant trace-reversed component. -/
theorem retarded_linearizedEinstein_pastCompact_spatial_kernel_exterior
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
        Integrable (fun y =>
          linearizedStressComponent T i j ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) ∧
        P.traceReversed.hComp ((coordinates 3).symm (t, x)) i j =
          (-4 * G) * ∫ y in K,
            linearizedStressComponent T i j ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) ∧
      ∀ Q : MetricPerturbation 3,
        (∀ i j, ContDiff ℝ ∞ (fun x => Q.traceReversed.hComp x i j)) →
        (∀ i j, (causalRelation 3).IsPastCompact (tsupport (fun x => Q.traceReversed.hComp x i j))) →
        (∀ x j, IsLorenzGauge Q x j) →
        (∀ x i j, linearizedEinstein Q x i j = (8 * Real.pi * G) * linearizedStressComponent T i j x) →
        Q = P := by
  obtain ⟨P, hPSmooth, hBarSmooth, hBarSupport, hGauge, hWave, hEinstein, hUnique⟩ :=
    retarded_linearizedEinstein_exists_unique G T hSmooth hSymm hPast hConserved
  refine ⟨P, hPSmooth, hBarSmooth, hBarSupport, hGauge, hWave, hEinstein, ?_, hUnique⟩
  intro t x hx i j
  let c := -16 * Real.pi * G
  let source := linearizedStressComponent T i j
  have hSourceSupport : tsupport source ⊆ tsupport T := by
    change tsupport ((fun u : ℝT[3, .down, .down] => (Tensor.basis _).repr u ![i, j]) ∘ T) ⊆ _
    exact tsupport_comp_subset (by simp) T
  let f : (wave).pastCompactFields rel :=
    ⟨⟨source, hSmooth i j⟩, CausalRelation.IsPastCompact.mono _ hPast
      (isClosed_tsupport _) hSourceSupport⟩
  have hOff (s : ℝ) (y : Space 3) (hy : y ∉ K) :
      retardedPastCompactCoordinateSource f s y = 0 := by
    change (Tensor.basis _).repr (T ((coordinates 3).symm (s, y))) ![i, j] = 0
    rw [hSource s y hy]
    simp
  let u : smoothFields 3 ℝ := ⟨fun p => P.traceReversed.hComp p i j, hBarSmooth i j⟩
  let v : smoothFields 3 ℝ := c • (localize).retardedSection green f
  have hFuture : (rel).IsPastCompact ((rel).causalFuture (tsupport T)) :=
    CausalRelation.IsPastCompact.causalFuture _ (Minkowski.hasCompactCausalDiamonds 3) hPast
  have hu : (rel).IsPastCompact (tsupport (u : X → ℝ)) :=
    CausalRelation.IsPastCompact.mono _ hFuture (isClosed_tsupport _) (hBarSupport i j)
  have hvSupport : tsupport (v : X → ℝ) ⊆ (rel).causalFuture (tsupport T) :=
    (tsupport_smul_subset_right (fun _ => c) ((localize).retardedSection green f : X → ℝ)).trans
      (((localize).retardedSection_support green f).trans ((rel).causalFuture_mono hSourceSupport))
  have hv : (rel).IsPastCompact (tsupport (v : X → ℝ)) :=
    CausalRelation.IsPastCompact.mono _ hFuture (isClosed_tsupport _) hvSupport
  have hR : KleinGordon.Spacetime.operator 0 ((localize).retardedSection green f) = f.val :=
    (localize).retardedSection_solves green f
  have hEq : KleinGordon.Spacetime.operator 0 u = KleinGordon.Spacetime.operator 0 v := by
    apply Subtype.ext
    rw [← native_massless_operator u]
    change minkowskiDalembertian (u : X → ℝ) =
      (KleinGordon.Spacetime.operator 0 (c • (localize).retardedSection green f) : X → ℝ)
    rw [map_smul, hR]
    funext p
    exact hWave p i j
  have huv : u = v := (localize).pastCompact_unique green hu hv hEq
  obtain ⟨hInt, hKernel⟩ := retarded_wave_pastCompact_spatial_kernel_exterior f K hK hOff t x hx
  refine ⟨hInt, ?_⟩
  have hValue := congrArg (fun w : smoothFields 3 ℝ => (w : X → ℝ)
    ((coordinates 3).symm (t, x))) huv
  change P.traceReversed.hComp ((coordinates 3).symm (t, x)) i j = c *
    ((localize).retardedSection green f : X → ℝ) ((coordinates 3).symm (t, x)) at hValue
  rw [hValue, hKernel, ← mul_assoc]
  have hFactor : c * (1 / (4 * Real.pi)) = -4 * G := by
    dsimp [c]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hFactor]
  rfl

end Coelestis.GeneralRelativity
