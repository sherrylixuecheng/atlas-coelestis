import Coelestis.GeneralRelativity.RetardedEinsteinPastCompactSpatialKernelAssembly
import Coelestis.GeneralRelativity.QuadrupoleStressMomentAssembly
import Coelestis.GeneralRelativity.QuadrupoleRetardedKernelBoundAssembly

/-!
# GR-09 · Quantified far-zone quadrupole approximation of the native metric

In flat spacetime with implemented signature `(+,-,-,-)` and light speed
one, take a smooth, past-compact, symmetric conserved covariant stress.
A common compact spatial region lies within radius `R` of the origin.
For an observer at radius `r > R`, uniform spatial-component amplitude
`B` and temporal Lipschitz constant `L` bound the error in replacing the
exact retarded metric kernel by the common time `t−r`. The component
quadrupole coefficient is `−2G/r` in the implemented convention.

The estimate for the radius-scaled trace reversal has independent terms
`B R/(r−R)` and `L R`, multiplied by spatial volume and `4|G|`.
The second term controls variation across the source light-crossing
time and persists at increasing radius with fixed source and bounds.
The transverse-traceless estimate multiplies this component error by the
explicit row sum of absolute projection coefficients. The proof transports
the native spatial measure and raised conservation to Cartesian coordinates,
then uses the exact exterior metric kernel and the stress second-moment
identity. The radiation flux law remains separate.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open GeneralRelativity.Metrics.Linearized GeneralRelativity.CoordinateMetric
open Minkowski KleinGordon.Spacetime SpaceTime minkowskiMatrix realLorentzTensor
  MeasureTheory Set
open scoped ContDiff NNReal

namespace Coelestis.GeneralRelativity

local notation "X" => SpaceTime 3
local notation "Y" => Fin 3 → ℝ
local notation "I" => Fin 1 ⊕ Fin 3

/-- A covariant native stress component evaluated in Cartesian time and space. -/
noncomputable def quadrupoleNativeStress (T : X → ℝT[3, .down, .down]) (i j : I)
    (s : ℝ) (y : Y) : ℝ :=
  linearizedStressComponent T i j ((coordinates 3).symm (s, (Space.equivPi 3).symm y))

/-- The energy second moment of the ordinary native stress in Cartesian space. -/
noncomputable def quadrupoleNativeEnergyMoment (T : X → ℝT[3, .down, .down])
    (i j : Fin 3) : ℝ → ℝ :=
  quadrupoleEnergyMoment (quadrupoleNativeStress T (Sum.inl 0) (Sum.inl 0)) i j

/-- Native position at the specified radius along a Cartesian unit direction. -/
noncomputable def quadrupoleNativeObserver (n : QuadrupoleDirection) (r : ℝ) : Space 3 :=
  r • (Space.equivPi 3).symm n.1

/-- Sum of absolute coefficients in one entry of the spatial TT projection. -/
noncomputable def quadrupoleNativeTTWeight (n : QuadrupoleDirection) (i j : Fin 3) : ℝ :=
  let projection := quadrupoleTransverse n
  ∑ k, ∑ l, |projection i k * projection l j - projection i j * projection l k / 2|

private lemma native_cartesian_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × Y => f ((coordinates 3).symm (z.1, (Space.equivPi 3).symm z.2))) := by
  exact hf.comp ((coordinates 3).symm.contDiff.comp
    (contDiff_fst.prodMk ((Space.equivPi 3).symm.contDiff.comp contDiff_snd)))

private lemma native_cartesian_time {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : Y) :
    deriv (fun s => f ((coordinates 3).symm (s, (Space.equivPi 3).symm y))) t =
      ∂_ (Sum.inl 0) f ((coordinates 3).symm (t, (Space.equivPi 3).symm y)) := by
  let z := (Space.equivPi 3).symm y
  let p := (coordinates 3).symm (t, z)
  have hLine : HasDerivAt (fun s : ℝ => (s, z)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have hPoint := (coordinates 3).symm.hasFDerivAt.comp_hasDerivAt t hLine
  have h := (hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt t hPoint
  change deriv (f ∘ ((coordinates 3).symm ∘ (fun s : ℝ => (s, z)))) t = _
  rw [h.deriv, SpaceTime.deriv_eq]
  change fderiv ℝ f p ((coordinates 3).symm (1, 0)) = fderiv ℝ f p (Lorentz.Vector.basis (Sum.inl 0))
  rw [← coordinates_basis_time, ContinuousLinearEquiv.symm_apply_apply]

private lemma native_cartesian_basis (k : Fin 3) :
    (Space.equivPi 3).symm (Pi.single k 1) = Space.basis k := by
  apply (Space.equivPi 3).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  change (Pi.single k 1 : Y) j = Space.basis k j
  simp [Pi.single_apply, Space.basis_apply, eq_comm]

private lemma native_cartesian_space {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : Fin 3) (t : ℝ) (y : Y) :
    quadrupoleSpatialDerivative k (fun z => f ((coordinates 3).symm (t, (Space.equivPi 3).symm z))) y =
      ∂_ (Sum.inr k) f ((coordinates 3).symm (t, (Space.equivPi 3).symm y)) := by
  let e := (Space.equivPi 3).symm
  let p := (coordinates 3).symm (t, e y)
  have hLine : HasFDerivAt (fun z : Y => (t, e z))
      ((0 : Y →L[ℝ] ℝ).prod e.toContinuousLinearMap) y :=
    (hasFDerivAt_const t y).prodMk e.hasFDerivAt
  have hPoint := (coordinates 3).symm.hasFDerivAt.comp y hLine
  have h := (hf.differentiable (by simp) p).hasFDerivAt.comp y hPoint
  change fderiv ℝ (f ∘ ((coordinates 3).symm ∘ (fun z : Y => (t, e z)))) y (Pi.single k 1) = _
  rw [h.fderiv, SpaceTime.deriv_eq]
  change fderiv ℝ f p ((coordinates 3).symm (0, (Space.equivPi 3).symm (Pi.single k 1))) =
    fderiv ℝ f p (Lorentz.Vector.basis (Sum.inr k))
  rw [native_cartesian_basis, ← coordinates_basis_space, ContinuousLinearEquiv.symm_apply_apply]

private lemma native_continuity (T : X → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j p, linearizedStressComponent T i j p = linearizedStressComponent T j i p)
    (hConserved : ∀ j p, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) p = 0)
    (t : ℝ) (y : Y) :
    let ρ := quadrupoleNativeStress T (Sum.inl 0) (Sum.inl 0)
    let J := fun i s z => -quadrupoleNativeStress T (Sum.inr i) (Sum.inl 0) s z
    let S := fun i j => quadrupoleNativeStress T (Sum.inr i) (Sum.inr j)
    (deriv (fun s => ρ s y) t + ∑ k, quadrupoleSpatialDerivative k (J k t) y = 0) ∧
      ∀ j, deriv (fun s => J j s y) t + ∑ k, quadrupoleSpatialDerivative k (S k j t) y = 0 := by
  let p := (coordinates 3).symm (t, (Space.equivPi 3).symm y)
  let F := linearizedStressComponent T
  have hSplit (j : I) :
      ∂_ (Sum.inl 0) (F (Sum.inl 0) j) p - ∑ k, ∂_ (Sum.inr k) (F (Sum.inr k) j) p = 0 := by
    simpa only [F, Fintype.sum_sum_type, Fin.sum_univ_one, minkowskiMatrix.inl_0_inl_0,
      minkowskiMatrix.inr_i_inr_i, one_mul, neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
      using hConserved j p
  constructor
  · have hρ : deriv (fun s => quadrupoleNativeStress T (Sum.inl 0) (Sum.inl 0) s y) t =
        ∂_ (Sum.inl 0) (F (Sum.inl 0) (Sum.inl 0)) p :=
      native_cartesian_time (hSmooth _ _) t y
    have hJ (i : Fin 3) :
        quadrupoleSpatialDerivative i (fun z => -quadrupoleNativeStress T (Sum.inr i) (Sum.inl 0) t z) y =
          -∂_ (Sum.inr i) (F (Sum.inr i) (Sum.inl 0)) p := by
      change quadrupoleSpatialDerivative i (fun z =>
        (-F (Sum.inr i) (Sum.inl 0)) ((coordinates 3).symm (t, (Space.equivPi 3).symm z))) y = _
      calc
        _ = ∂_ (Sum.inr i) (-F (Sum.inr i) (Sum.inl 0)) p :=
          native_cartesian_space (f := -F (Sum.inr i) (Sum.inl 0))
            ((hSmooth (Sum.inr i) (Sum.inl 0)).neg) i t y
        _ = _ := SpaceTime.deriv_neg_at _ _ _
    change deriv (fun s => quadrupoleNativeStress T (Sum.inl 0) (Sum.inl 0) s y) t +
      ∑ k, quadrupoleSpatialDerivative k (fun z => -quadrupoleNativeStress T (Sum.inr k) (Sum.inl 0) t z) y = 0
    simp only [hρ, hJ, Finset.sum_neg_distrib]
    simpa only [sub_eq_add_neg] using hSplit (Sum.inl 0)
  · intro j
    have hJ : deriv (fun s => -quadrupoleNativeStress T (Sum.inr j) (Sum.inl 0) s y) t =
        -∂_ (Sum.inl 0) (F (Sum.inl 0) (Sum.inr j)) p := by
      have hEq : F (Sum.inr j) (Sum.inl 0) = F (Sum.inl 0) (Sum.inr j) :=
        funext (hSymm _ _)
      change deriv (fun s => (-F (Sum.inr j) (Sum.inl 0))
        ((coordinates 3).symm (s, (Space.equivPi 3).symm y))) t = _
      calc
        _ = ∂_ (Sum.inl 0) (-F (Sum.inr j) (Sum.inl 0)) p :=
          native_cartesian_time (f := -F (Sum.inr j) (Sum.inl 0))
            ((hSmooth (Sum.inr j) (Sum.inl 0)).neg) t y
        _ = -∂_ (Sum.inl 0) (F (Sum.inr j) (Sum.inl 0)) p := SpaceTime.deriv_neg_at _ _ _
        _ = _ := by rw [hEq]
    have hS (i : Fin 3) :
        quadrupoleSpatialDerivative i (quadrupoleNativeStress T (Sum.inr i) (Sum.inr j) t) y =
          ∂_ (Sum.inr i) (F (Sum.inr i) (Sum.inr j)) p :=
      native_cartesian_space (hSmooth _ _) i t y
    change deriv (fun s => -quadrupoleNativeStress T (Sum.inr j) (Sum.inl 0) s y) t +
      ∑ k, quadrupoleSpatialDerivative k (quadrupoleNativeStress T (Sum.inr k) (Sum.inr j) t) y = 0
    simp only [hJ, hS]
    linarith [hSplit (Sum.inr j)]

private lemma native_cartesian_norm (y : Space 3) :
    ‖(WithLp.toLp 2 ((Space.equivPi 3) y) : EuclideanSpace ℝ (Fin 3))‖ = ‖y‖ := by
  have hEq :
      (WithLp.toLp 2 ((Space.equivPi 3) y) : EuclideanSpace ℝ (Fin 3)) = Space.basis.repr y := by
    ext i
    exact (Space.basis_repr_apply y i).symm
  rw [hEq, LinearIsometryEquiv.norm_map]

private def quadrupoleCartesianDirection (n : QuadrupoleDirection) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 n.1

private lemma quadrupole_direction_norm (n : QuadrupoleDirection) :
    ‖quadrupoleCartesianDirection n‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  change √(∑ i, ‖n.1 i‖ ^ 2) = 1
  simp only [Real.norm_eq_abs, sq_abs, n.2, Real.sqrt_one]

private lemma quadrupole_observer_norm (n : QuadrupoleDirection) {r : ℝ} (hr : 0 ≤ r) :
    ‖quadrupoleNativeObserver n r‖ = r := by
  rw [quadrupoleNativeObserver, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    ← native_cartesian_norm, ContinuousLinearEquiv.apply_symm_apply]
  change r * ‖quadrupoleCartesianDirection n‖ = r
  rw [quadrupole_direction_norm, mul_one]

private lemma native_cartesian_distance (n : QuadrupoleDirection) (r : ℝ) (y : Space 3) :
    quadrupoleRetardedDistance (quadrupoleCartesianDirection n) r (Space.equivPi 3 y) = ‖y - quadrupoleNativeObserver n r‖ := by
  rw [quadrupoleRetardedDistance, norm_sub_rev y, ← native_cartesian_norm]
  congr 1

private lemma native_cartesian_setIntegral (K : Set (Space 3)) (g : Y → ℝ) :
    (∫ y in (Space.equivPi 3) '' K, g y) = ∫ x in K, g ((Space.equivPi 3) x) := by
  let e := Space.equivPi 3
  have he : MeasurableEmbedding (e : Space 3 → Y) := e.toHomeomorph.measurableEmbedding
  have hVolume : MeasurePreserving (e : Space 3 → Y) volume volume :=
    Sphere3.equivPi_measurePreserving 3
  have hMap := he.restrict_map (volume : Measure (Space 3)) (e '' K)
  rw [hVolume.map_eq, Set.preimage_image_eq _ e.injective] at hMap
  have hPres : MeasurePreserving e (volume.restrict K) (volume.restrict (e '' K)) :=
    ⟨he.measurable, hMap.symm⟩
  exact (hPres.integral_comp he g).symm

/-- The component error of the common-time energy quadrupole approximation to the native retarded metric. -/
theorem retarded_linearizedEinstein_quadrupole_component_bound
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (n : QuadrupoleDirection) (R r B t : ℝ) (L : ℝ≥0)
    (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ y ∈ K, ‖y‖ ≤ R)
    (hAmplitude : ∀ i j s y, y ∈ K →
      |linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L
      (fun s => linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * P.traceReversed.hComp ((coordinates 3).symm (t, quadrupoleNativeObserver n r))
            (Sum.inr i) (Sum.inr j) +
          2 * G * deriv (deriv (quadrupoleNativeEnergyMoment T i j)) (t - r)| ≤
            4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R) := by
  obtain ⟨P, _, hReg, hSupport, hGauge, _, hEinstein, hKernel, _⟩ :=
    retarded_linearizedEinstein_pastCompact_spatial_kernel_exterior G T hSmooth hSymm hPast
      hConserved K hK hSource
  refine ⟨P, hReg, hSupport, hGauge, hEinstein, ?_⟩
  intro i j
  let e := Space.equivPi 3
  let Kc : Set Y := e '' K
  let ρ := quadrupoleNativeStress T (Sum.inl 0) (Sum.inl 0)
  let J := fun k s y => -quadrupoleNativeStress T (Sum.inr k) (Sum.inl 0) s y
  let S := fun k l => quadrupoleNativeStress T (Sum.inr k) (Sum.inr l)
  let x := quadrupoleNativeObserver n r
  let d := quadrupoleRetardedDistance (quadrupoleCartesianDirection n) r
  have hCartK : IsCompact Kc := hK.image e.continuous
  have hOff (k l : I) (s : ℝ) (y : Y) (hy : y ∉ Kc) :
      quadrupoleNativeStress T k l s y = 0 := by
    have h : e.symm y ∉ K := fun h => hy ⟨e.symm y, h, e.apply_symm_apply y⟩
    simp [quadrupoleNativeStress, linearizedStressComponent, hSource s (e.symm y) h, e]
  have hρ : ContDiff ℝ ∞ (Function.uncurry ρ) := native_cartesian_smooth (hSmooth _ _)
  have hJ (k : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (J k)) :=
    (native_cartesian_smooth (hSmooth (Sum.inr k) (Sum.inl 0))).neg
  have hS (k l : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (S k l)) :=
    native_cartesian_smooth (hSmooth _ _)
  have hJOff (k : Fin 3) (s : ℝ) (y : Y) (hy : y ∉ Kc) : J k s y = 0 := by
    simp [J, hOff _ _ s y hy]
  have hSSymm (k l : Fin 3) (s : ℝ) (y : Y) : S k l s y = S l k s y :=
    hSymm _ _ _
  have hEnergy (s : ℝ) (y : Y) :
      deriv (fun v => ρ v y) s + ∑ k, quadrupoleSpatialDerivative k (J k s) y = 0 :=
    (native_continuity T hSmooth hSymm hConserved s y).1
  have hMomentum (k : Fin 3) (s : ℝ) (y : Y) :
      deriv (fun v => J k v y) s + ∑ l, quadrupoleSpatialDerivative l (S l k s) y = 0 :=
    (native_continuity T hSmooth hSymm hConserved s y).2 k
  have hMoment :
      deriv (deriv (quadrupoleNativeEnergyMoment T i j)) (t - r) = 2 * ∫ y, S i j (t - r) y :=
    (quadrupole_stress_moment_derivatives ρ J S hρ hJ hS Kc hCartK (hOff _ _) hJOff
      (fun k l => hOff (Sum.inr k) (Sum.inr l)) hSSymm hEnergy hMomentum i j (t - r)).2.deriv
  have hRestrict : (∫ y in Kc, S i j (t - r) y) = ∫ y, S i j (t - r) y := by
    rw [← integral_indicator hCartK.isClosed.measurableSet]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ Kc
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, show S i j (t - r) y = 0 from hOff _ _ _ y hy]
  have hx : x ∉ K := by
    intro hx
    have hb := hRadius x hx
    change ‖quadrupoleNativeObserver n r‖ ≤ R at hb
    rw [quadrupole_observer_norm n (hR.trans hr.le)] at hb
    exact (not_le_of_gt hr) hb
  have hDistance (y : Space 3) : d (e y) = ‖y - x‖ := native_cartesian_distance n r y
  have hEquiv (s : ℝ) (y : Space 3) :
      S i j s (e y) = linearizedStressComponent T (Sum.inr i) (Sum.inr j)
        ((coordinates 3).symm (s, y)) := by
    change linearizedStressComponent T (Sum.inr i) (Sum.inr j)
      ((coordinates 3).symm (s, e.symm (e y))) = _
    rw [e.symm_apply_apply]
  let A : ℝ := ∫ y in Kc, S i j (t - d y) y / d y
  let M : ℝ := ∫ y in Kc, S i j (t - r) y
  have hActual : P.traceReversed.hComp ((coordinates 3).symm (t, x)) (Sum.inr i) (Sum.inr j) =
      (-4 * G) * A := by
    rw [(hKernel t x hx (Sum.inr i) (Sum.inr j)).2]
    dsimp [A, Kc]
    rw [native_cartesian_setIntegral]
    change (-4 * G) * (∫ y in K,
      linearizedStressComponent T (Sum.inr i) (Sum.inr j)
        ((coordinates 3).symm (t - ‖y - x‖, y)) / ‖y - x‖) =
      (-4 * G) * (∫ y in K, S i j (t - d (e y)) (e y) / d (e y))
    simp only [hDistance, hEquiv]
  have hRcart (y : Y) (hy : y ∈ Kc) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ ≤ R := by
    obtain ⟨z, hz, rfl⟩ := hy
    rw [native_cartesian_norm]
    exact hRadius z hz
  have hAcart (s : ℝ) (y : Y) (hy : y ∈ Kc) : |S i j s y| ≤ B := by
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hEquiv]
    exact hAmplitude i j s z hz
  have hTcart (y : Y) (hy : y ∈ Kc) : LipschitzWith L (fun s => S i j s y) := by
    obtain ⟨z, hz, rfl⟩ := hy
    simpa only [hEquiv] using hTime i j z hz
  have hVolume : volume Kc = volume K := by
    have hm := (Sphere3.equivPi_measurePreserving 3).measure_preimage hCartK.isClosed.measurableSet.nullMeasurableSet
    change volume (e ⁻¹' Kc) = volume Kc at hm
    rw [show e ⁻¹' Kc = K from Set.preimage_image_eq _ e.injective] at hm
    exact hm.symm
  have hErr : |r * A - M| ≤ (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R) := by
    rw [← hVolume]
    exact quadrupole_retarded_kernel_common_time_bound (S i j) (hS i j).continuous Kc hCartK
      (quadrupoleCartesianDirection n) (quadrupole_direction_norm n) R r B t L hR hr hB hRcart hAcart hTcart
  change |r * P.traceReversed.hComp ((coordinates 3).symm (t, x)) (Sum.inr i) (Sum.inr j) +
    2 * G * deriv (deriv (quadrupoleNativeEnergyMoment T i j)) (t - r)| ≤ _
  rw [hActual, hMoment, ← hRestrict]
  change |r * ((-4 * G) * A) + 2 * G * (2 * M)| ≤ _
  rw [show r * ((-4 * G) * A) + 2 * G * (2 * M) = (-4 * G) * (r * A - M) by ring, abs_mul]
  have hScale : |(-4 : ℝ) * G| = 4 * |G| := by rw [abs_mul]; norm_num
  rw [hScale, mul_assoc (4 * |G|)]
  exact mul_le_mul_of_nonneg_left hErr (by positivity)

private lemma quadrupoleTT_row (n : QuadrupoleDirection)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (quadrupoleTT n A) i j = ∑ k, ∑ l,
      (quadrupoleTransverse n i k * quadrupoleTransverse n l j -
        quadrupoleTransverse n i j * quadrupoleTransverse n l k / 2) * A k l := by
  let projection := quadrupoleTransverse n
  have hOuter : (projection * A * projection) i j =
      ∑ k, ∑ l, (projection i k * projection l j) * A k l := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hTrace : (Matrix.trace (projection * A) / 2) * projection i j =
      ∑ k, ∑ l, (projection i j * projection l k / 2) * A k l := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  change (projection * A * projection) i j - (Matrix.trace (projection * A) / 2) * projection i j = _
  rw [hOuter, hTrace]
  simp only [← Finset.sum_sub_distrib, sub_mul, projection]

private lemma quadrupoleTT_linear_bound (n : QuadrupoleDirection)
    (A M : Matrix (Fin 3) (Fin 3) ℝ) (r c E : ℝ)
    (hError : ∀ k l, |r * A k l + c * M k l| ≤ E) (i j : Fin 3) :
    |r * quadrupoleTT n A i j + c * quadrupoleTT n M i j| ≤ quadrupoleNativeTTWeight n i j * E := by
  let projection := quadrupoleTransverse n
  let coeff (k l : Fin 3) := projection i k * projection l j -
    projection i j * projection l k / 2
  let err (k l : Fin 3) := r * A k l + c * M k l
  have hRow : r * quadrupoleTT n A i j + c * quadrupoleTT n M i j =
      ∑ k, ∑ l, coeff k l * err k l := by
    rw [quadrupoleTT_row, quadrupoleTT_row]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp [coeff, err, projection]
    ring
  rw [hRow]
  change |∑ k, ∑ l, coeff k l * err k l| ≤ (∑ k, ∑ l, |coeff k l|) * E
  calc
    _ ≤ ∑ k, ∑ l, |coeff k l * err k l| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      simp only [Finset.sum_mul, abs_mul]
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left (hError k l) (abs_nonneg _)

/-- The same radius-scaled error in the native metric after the actual spatial TT projection. -/
theorem retarded_linearizedEinstein_quadrupole_tt_bound
    (G : ℝ) (T : SpaceTime 3 → ℝT[3, .down, .down])
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (linearizedStressComponent T i j))
    (hSymm : ∀ i j x, linearizedStressComponent T i j x = linearizedStressComponent T j i x)
    (hPast : (causalRelation 3).IsPastCompact (tsupport T))
    (hConserved : ∀ j x, ∑ i, (η i i : ℝ) * ∂_ i (linearizedStressComponent T i j) x = 0)
    (K : Set (Space 3)) (hK : IsCompact K)
    (hSource : ∀ s y, y ∉ K → T ((coordinates 3).symm (s, y)) = 0)
    (n : QuadrupoleDirection) (R r B t : ℝ) (L : ℝ≥0)
    (hR : 0 ≤ R) (hr : R < r) (hB : 0 ≤ B)
    (hRadius : ∀ y ∈ K, ‖y‖ ≤ R)
    (hAmplitude : ∀ i j s y, y ∈ K →
      |linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y))| ≤ B)
    (hTime : ∀ i j y, y ∈ K → LipschitzWith L
      (fun s => linearizedStressComponent T (Sum.inr i) (Sum.inr j) ((coordinates 3).symm (s, y)))) :
    ∃ P : MetricPerturbation 3,
      (∀ i j, ContDiff ℝ ∞ (fun p => P.traceReversed.hComp p i j)) ∧
      (∀ i j, tsupport (fun p => P.traceReversed.hComp p i j) ⊆
        (causalRelation 3).causalFuture (tsupport T)) ∧
      (∀ p j, IsLorenzGauge P p j) ∧
      (∀ p i j, linearizedEinstein P p i j = (8 * Real.pi * G) * linearizedStressComponent T i j p) ∧
      ∀ i j : Fin 3,
        |r * quadrupoleTT n (fun k l =>
            P.traceReversed.hComp ((coordinates 3).symm (t, quadrupoleNativeObserver n r))
              (Sum.inr k) (Sum.inr l)) i j +
          2 * G * quadrupoleTT n (fun k l =>
            deriv (deriv (quadrupoleNativeEnergyMoment T k l)) (t - r)) i j| ≤
          quadrupoleNativeTTWeight n i j *
            (4 * |G| * (volume K).toReal * (B * R / (r - R) + (L : ℝ) * R)) := by
  obtain ⟨P, hReg, hSupport, hGauge, hEinstein, hError⟩ :=
    retarded_linearizedEinstein_quadrupole_component_bound G T hSmooth hSymm hPast hConserved
      K hK hSource n R r B t L hR hr hB hRadius hAmplitude hTime
  refine ⟨P, hReg, hSupport, hGauge, hEinstein, ?_⟩
  intro i j
  exact quadrupoleTT_linear_bound n _ _ r (2 * G) _ hError i j

end Coelestis.GeneralRelativity
