import Coelestis.Elasticity.EshelbyWeightedConfocalVolume
import Coelestis.Elasticity.EshelbyNewtonianDensityDerivative
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EA-14 · Directional derivatives of ellipsoidal Newtonian moments

For positive semiaxes, translating the clipped deficit, its square, and
its product with a coordinate gives first and second coordinate moments of
the actual Newtonian volume potential. The interface is a linear image of
the Euclidean unit sphere and has zero volume. These identities supply
the volume moments used in Eshelby's ellipsoidal inclusion potential
(1957), DOI 10.1098/rspa.1957.0133. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

/-- A Newtonian volume potential with a specified density on the ellipsoid. -/
noncomputable def eshelbyEllipsoidDensityPotential (a : Fin 3 → ℝ) (g : Position → ℝ)
    (x : Position) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ y in eshelbyEllipsoidRegion a, g y * ‖x - y‖⁻¹

/-- The ambient ellipsoidal deficit before clipping. -/
noncomputable def eshelbyEllipsoidDeficit (a : Fin 3 → ℝ) (y : Position) : ℝ :=
  eshelbyConfocalDeficit a (ofLp y) 0

/-- The ellipsoid interface has zero volume. -/
theorem eshelby_ellipsoid_interface_measure_zero (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    (volume : Measure Position) {y | eshelbyEllipsoidDeficit a y = 0} = 0 := by
  let e : Position ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let D : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (a i) (ha i).ne'
  let A : Position ≃L[ℝ] Position := (e.trans D.toContinuousLinearEquiv).trans e.symm
  have hNull : (volume : Measure Position) (A '' sphere 0 1) = 0 := by
    rw [Measure.addHaar_image_continuousLinearEquiv, Measure.addHaar_sphere, mul_zero]
  apply measure_mono_null _ hNull
  intro y hy
  let z : Position := toLp 2 (fun i => ofLp y i / a i)
  have hQ : eshelbyConfocalLevel a (ofLp y) 0 = 1 :=
    (sub_eq_zero.mp (show 1 - eshelbyConfocalLevel a (ofLp y) 0 = 0 from hy)).symm
  have hSum : (∑ i, (ofLp y i / a i) ^ 2) = 1 := by
    simp only [div_pow]
    simpa only [eshelbyConfocalLevel, add_zero] using hQ
  have hSphere : z ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖ofLp y i / a i‖ ^ 2) = 1
    rw [show (∑ i, ‖ofLp y i / a i‖ ^ 2) = 1 by simpa only [Real.norm_eq_abs, sq_abs] using hSum,
      Real.sqrt_one]
  refine ⟨z, hSphere, ?_⟩
  ext i
  change a i * (ofLp y i / a i) = ofLp y i
  field_simp [(ha i).ne']

private theorem ellipsoid_deficit_contDiff (a : Fin 3 → ℝ) :
    ContDiff ℝ 1 (eshelbyEllipsoidDeficit a) := by
  unfold eshelbyEllipsoidDeficit eshelbyConfocalDeficit eshelbyConfocalLevel
  let e : Position ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  change ContDiff ℝ 1 (fun y : Position => 1 - ∑ i, (e y i) ^ 2 / (a i ^ 2 + 0))
  simp only [Fin.sum_univ_three]
  fun_prop

private theorem ellipsoid_coordinate_hasDerivAt (y : Position) (i j : Fin 3) :
    HasDerivAt (fun t : ℝ => ofLp (y + t • (toLp 2 (Pi.single i (1 : ℝ)) : Position)) j)
      ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) 0 := by
  simpa only [ofLp_add, ofLp_smul, ofLp_toLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using
    (((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)).const_add (ofLp y j))

private theorem ellipsoid_deficit_hasDerivAt (a : Fin 3 → ℝ) (y : Position) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => eshelbyEllipsoidDeficit a (y + t • toLp 2 (Pi.single i (1 : ℝ))))
      (-(2 / a i ^ 2) * ofLp y i) 0 := by
  have h (j : Fin 3) := ((ellipsoid_coordinate_hasDerivAt y i j).pow 2).div_const (a j ^ 2)
  let D (j : Fin 3) := (2 * ofLp y j * ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)) / a j ^ 2
  have hSum : HasDerivAt (fun t : ℝ => 1 -
      ∑ j : Fin 3, ofLp (y + t • (toLp 2 (Pi.single i (1 : ℝ)) : Position)) j ^ 2 / a j ^ 2)
      (-(∑ j, D j)) 0 := by
    simpa only [Fin.sum_univ_three, zero_smul, add_zero, Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.add_apply, Pi.pow_apply, D] using
      (((h 0).add (h 1)).add (h 2)).const_sub (1 : ℝ)
  convert hSum using 1
  · simp only [eshelbyEllipsoidDeficit, eshelbyConfocalDeficit, eshelbyConfocalLevel, add_zero]
  · rw [Finset.sum_eq_single i]
    · simp only [D, Pi.single_eq_same, mul_one]
      ring
    · intro j _ hji
      simp [D, Pi.single_eq_of_ne hji]
    · simp

set_option maxHeartbeats 800000 in
private theorem ellipsoid_density_potential_hasDerivAt (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x b : Position) (F D E : Position → ℝ) (hF : LocallyLipschitz F)
      (hD : Measurable D) (hFE : ∀ y ∈ eshelbyEllipsoidRegion a, F y = E y)
      (hFZ : ∀ y ∉ eshelbyEllipsoidRegion a, F y = 0)
      (hDi : ∀ y, 0 < eshelbyEllipsoidDeficit a y → HasDerivAt (fun t : ℝ => F (y + t • b)) (D y) 0)
      (hDo : ∀ y, eshelbyEllipsoidDeficit a y < 0 → ∀ᶠ t : ℝ in 𝓝 0, F (y + t • b) = 0) :
      HasDerivAt (fun t : ℝ => eshelbyEllipsoidDensityPotential a E (x + t • b)) (eshelbyEllipsoidDensityPotential a D x) 0 := by
  let Ω := eshelbyEllipsoidRegion a
  let k (y : Position) := ‖x - y‖⁻¹
  let C := (4 * Real.pi)⁻¹
  have hΩ : IsCompact Ω := isCompact_eshelby_ellipsoid_region a ha
  have hmΩ : MeasurableSet Ω := hΩ.isClosed.measurableSet
  have hM (y : Position) : y ∈ Ω ↔ 0 ≤ eshelbyEllipsoidDeficit a y := by
    change eshelbyConfocalLevel a (ofLp y) 0 ≤ 1 ↔ 0 ≤ 1 - eshelbyConfocalLevel a (ofLp y) 0
    exact sub_nonneg.symm
  have hCap (F : Position → ℝ) (hZ : ∀ y ∉ Ω, F y = 0) : HasCompactSupport F := by
    apply hΩ.of_isClosed_subset (isClosed_tsupport F)
    apply closure_minimal _ hΩ.isClosed
    intro y hy
    by_contra hn
    exact (Function.mem_support.mp hy) (hZ y hn)
  have hBoundary : ∀ᵐ y ∂(volume : Measure Position), eshelbyEllipsoidDeficit a y ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using eshelby_ellipsoid_interface_measure_zero a ha
  let G := Ω.indicator D
  have hGZ (y : Position) (hy : y ∉ Ω) : G y = 0 := indicator_of_notMem hy _
  have hGMeas : Measurable G := hD.indicator hmΩ
  have hAE : ∀ᵐ y ∂(volume : Measure Position),
      HasDerivAt (fun t : ℝ => F (y + t • b)) (G y) 0 := by
    filter_upwards [hBoundary] with y hy
    rcases lt_or_gt_of_ne hy with hNeg | hPos
    · rw [hGZ y (fun h => hNeg.not_ge ((hM y).mp h))]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hDo y hNeg)
    · rw [show G y = D y from indicator_of_mem ((hM y).mpr hPos.le) _]
      exact hDi y hPos
  have hRaw := eshelby_newtonian_density_hasDerivAt F G hF (hCap F hFZ) hGMeas (hCap G hGZ) x b hAE
  have hEq (q : Position) : (∫ y, F y * ‖q - y‖⁻¹) = ∫ y in Ω, E y * ‖q - y‖⁻¹ := by
    rw [← integral_indicator hmΩ]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Ω
    · simp only [indicator_of_mem hy, hFE y hy]
    · simp only [indicator_of_notMem hy, hFZ y hy, zero_mul]
  have hDEq : (∫ y, G y * k y) = ∫ y in Ω, D y * k y := by
    rw [← integral_indicator hmΩ]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Ω
    · simp only [G, indicator_of_mem hy]
    · simp only [G, indicator_of_notMem hy, zero_mul]
  have hDEq' : (∫ y, G y * ‖x - y‖⁻¹) = ∫ y in Ω, D y * ‖x - y‖⁻¹ := hDEq
  have hTranslate : (fun t : ℝ => ∫ y, F y * ‖x + t • b - y‖⁻¹) =
      (fun t : ℝ => ∫ y in Ω, E y * ‖x + t • b - y‖⁻¹) :=
    funext fun t => hEq (x + t • b)
  rw [hDEq', hTranslate] at hRaw
  exact hRaw.const_mul C

private theorem ellipsoid_density_potential_const_mul (a : Fin 3 → ℝ) (x : Position)
    (r : ℝ) (f : Position → ℝ) :
    eshelbyEllipsoidDensityPotential a (fun y => r * f y) x =
      r * eshelbyEllipsoidDensityPotential a f x := by
  unfold eshelbyEllipsoidDensityPotential
  simp_rw [mul_assoc, integral_const_mul]
  exact mul_left_comm _ _ _

private theorem ellipsoid_density_potential_sub_scaled (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Position) (r : ℝ) (f g : Position → ℝ) (hf : Continuous f) (hg : Continuous g) :
    eshelbyEllipsoidDensityPotential a (fun y => f y - r * g y) x =
      eshelbyEllipsoidDensityPotential a f x - r * eshelbyEllipsoidDensityPotential a g x := by
  let Ω := eshelbyEllipsoidRegion a
  let k (y : Position) := ‖x - y‖⁻¹
  let C := (4 * Real.pi)⁻¹
  have hΩ : IsCompact Ω := isCompact_eshelby_ellipsoid_region a ha
  have hK : IntegrableOn k Ω := by
    simpa only [k, norm_sub_rev] using (locallyIntegrable_inv_norm_sub x).integrableOn_isCompact hΩ
  have hF : IntegrableOn (fun y => f y * k y) Ω :=
    IntegrableOn.continuousOn_mul hf.continuousOn hK hΩ
  have hG : IntegrableOn (fun y => g y * k y) Ω :=
    IntegrableOn.continuousOn_mul hg.continuousOn hK hΩ
  change C * (∫ y in Ω, (f y - r * g y) * k y) =
    C * (∫ y in Ω, f y * k y) - r * (C * (∫ y in Ω, g y * k y))
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub hF (hG.const_mul r), integral_const_mul, mul_sub, mul_left_comm C r]

set_option maxHeartbeats 800000 in
private theorem ellipsoid_density_moment_first (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (x b : Position) (i : Fin 3)
    (P p c : Position → ℝ) (hPEq : P = eshelbyEllipsoidDeficit a)
    (hp : LocallyLipschitz p)
    (hClip : ∀ y ∈ eshelbyEllipsoidRegion a, p y = P y)
    (hPz : ∀ y ∉ eshelbyEllipsoidRegion a, p y = 0)
    (hGe : ∀ y, 0 < P y → ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = P (y + t • b))
    (hPzero : ∀ y, P y < 0 → ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = 0)
    (hDX : ∀ y, HasDerivAt (fun t : ℝ => P (y + t • b)) (-(2 / a i ^ 2) * c y) 0)
    (hc : Continuous c) :
    HasDerivAt (fun t : ℝ => eshelbyEllipsoidDensityPotential a P (x + t • b))
      (-(2 / a i ^ 2) * eshelbyEllipsoidDensityPotential a c x) 0 := by
  have hApply := ellipsoid_density_potential_hasDerivAt a ha x b
  have hSignPos (y : Position) (hy : 0 < eshelbyEllipsoidDeficit a y) : 0 < P y := by simpa only [hPEq] using hy
  have hSignNeg (y : Position) (hy : eshelbyEllipsoidDeficit a y < 0) : P y < 0 := by simpa only [hPEq] using hy
  have h1 := hApply p (fun y => -(2 / a i ^ 2) * c y) P hp
    (measurable_const.mul hc.measurable) hClip
    hPz (fun y hy => (hDX y).congr_of_eventuallyEq (hGe y (hSignPos y hy)))
    (fun y hy => hPzero y (hSignNeg y hy))
  rw [ellipsoid_density_potential_const_mul a x (-(2 / a i ^ 2)) c] at h1
  exact h1

set_option maxHeartbeats 800000 in
private theorem ellipsoid_density_moment_square (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (x b : Position) (i : Fin 3)
    (P p c : Position → ℝ) (hPEq : P = eshelbyEllipsoidDeficit a)
    (hp : LocallyLipschitz p)
    (hClip : ∀ y ∈ eshelbyEllipsoidRegion a, p y = P y)
    (hPz : ∀ y ∉ eshelbyEllipsoidRegion a, p y = 0)
    (hGe : ∀ y, 0 < P y → ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = P (y + t • b))
    (hPzero : ∀ y, P y < 0 → ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = 0)
    (hDX : ∀ y, HasDerivAt (fun t : ℝ => P (y + t • b)) (-(2 / a i ^ 2) * c y) 0)
    (hP : Continuous P) (hc : Continuous c) :
    HasDerivAt (fun t : ℝ => eshelbyEllipsoidDensityPotential a (fun y => P y ^ 2) (x + t • b))
      (-(4 / a i ^ 2) * eshelbyEllipsoidDensityPotential a (fun y => P y * c y) x) 0 := by
  have hApply := ellipsoid_density_potential_hasDerivAt a ha x b
  have hSignPos (y : Position) (hy : 0 < eshelbyEllipsoidDeficit a y) : 0 < P y := by simpa only [hPEq] using hy
  have hSignNeg (y : Position) (hy : eshelbyEllipsoidDeficit a y < 0) : P y < 0 := by simpa only [hPEq] using hy
  have hSq : ContDiff ℝ 1 (fun r : ℝ => r ^ 2) := contDiff_id.pow 2
  have h2 := hApply (fun y => p y ^ 2) (fun y => -(4 / a i ^ 2) * (P y * c y))
    (fun y => P y ^ 2) (hSq.locallyLipschitz.comp hp)
    (measurable_const.mul (hP.measurable.mul hc.measurable))
    (fun y hy => by rw [hClip y hy])
    (fun y hy => by rw [hPz y hy, zero_pow (by decide : (2 : ℕ) ≠ 0)])
    (fun y hy => by
      have hh := ((hDX y).pow 2).congr_of_eventuallyEq ((hGe y (hSignPos y hy)).mono fun t ht => congrArg (· ^ 2) ht)
      convert hh using 1
      simp only [zero_smul, add_zero, Nat.cast_ofNat]
      ring)
    (fun y hy => (hPzero y (hSignNeg y hy)).mono fun t ht => by
      rw [ht, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  rw [ellipsoid_density_potential_const_mul a x (-(4 / a i ^ 2)) (fun y => P y * c y)] at h2
  exact h2

set_option maxHeartbeats 800000 in
private theorem ellipsoid_density_moment_coordinate (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (x b : Position) (i : Fin 3)
    (P p c : Position → ℝ) (hPEq : P = eshelbyEllipsoidDeficit a)
    (hp : LocallyLipschitz p)
    (hClip : ∀ y ∈ eshelbyEllipsoidRegion a, p y = P y)
    (hPz : ∀ y ∉ eshelbyEllipsoidRegion a, p y = 0)
    (hGe : ∀ y, 0 < P y → ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = P (y + t • b))
    (hPzero : ∀ y, P y < 0 → ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = 0)
    (hDX : ∀ y, HasDerivAt (fun t : ℝ => P (y + t • b)) (-(2 / a i ^ 2) * c y) 0)
    (hP : Continuous P) (hc : ContDiff ℝ 1 c)
    (hDC : ∀ y, HasDerivAt (fun t : ℝ => c (y + t • b)) 1 0) :
    HasDerivAt (fun t : ℝ => eshelbyEllipsoidDensityPotential a (fun y => P y * c y) (x + t • b))
      (eshelbyEllipsoidDensityPotential a P x -
        (2 / a i ^ 2) * eshelbyEllipsoidDensityPotential a (fun y => c y ^ 2) x) 0 := by
  have hApply := ellipsoid_density_potential_hasDerivAt a ha x b
  have hSignPos (y : Position) (hy : 0 < eshelbyEllipsoidDeficit a y) : 0 < P y := by simpa only [hPEq] using hy
  have hSignNeg (y : Position) (hy : eshelbyEllipsoidDeficit a y < 0) : P y < 0 := by simpa only [hPEq] using hy
  have hMul : ContDiff ℝ 1 (fun r : ℝ × ℝ => r.1 * r.2) := contDiff_fst.mul contDiff_snd
  have h3 := hApply (fun y => p y * c y) (fun y => P y - (2 / a i ^ 2) * c y ^ 2)
    (fun y => P y * c y) (hMul.locallyLipschitz.comp (hp.prodMk hc.locallyLipschitz))
    (hP.measurable.sub (measurable_const.mul (hc.continuous.measurable.pow_const 2)))
    (fun y hy => by rw [hClip y hy])
    (fun y hy => by rw [hPz y hy, zero_mul])
    (fun y hy => by
      have hh := ((hDX y).mul (hDC y)).congr_of_eventuallyEq
        ((hGe y (hSignPos y hy)).mono fun t ht => congrArg (· * c (y + t • b)) ht)
      convert hh using 1
      simp only [zero_smul, add_zero]
      ring)
    (fun y hy => (hPzero y (hSignNeg y hy)).mono fun t ht => by
      rw [ht, zero_mul])
  rw [ellipsoid_density_potential_sub_scaled a ha x (2 / a i ^ 2) P (fun y => c y ^ 2)
    hP (hc.continuous.pow 2)] at h3
  exact h3

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The first two deficit powers give the coordinate-weighted Newtonian moments by differentiation. -/
theorem eshelby_ellipsoid_density_moment_derivatives (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Position) (i : Fin 3) :
    let P := eshelbyEllipsoidDeficit a
    let c := fun (y : Position) => ofLp y i
    let b := toLp 2 (Pi.single i (1 : ℝ))
    let U := eshelbyEllipsoidDensityPotential a
    HasDerivAt (fun t : ℝ => U P (x + t • b)) (-(2 / a i ^ 2) * U c x) 0 ∧
      HasDerivAt (fun t : ℝ => U (fun y => P y ^ 2) (x + t • b))
        (-(4 / a i ^ 2) * U (fun y => P y * c y) x) 0 ∧
      HasDerivAt (fun t : ℝ => U (fun y => P y * c y) (x + t • b))
        (U P x - (2 / a i ^ 2) * U (fun y => c y ^ 2) x) 0 := by
  let P := eshelbyEllipsoidDeficit a
  let p (y : Position) := max 0 (P y)
  let c (y : Position) := ofLp y i
  let b : Position := toLp 2 (Pi.single i (1 : ℝ))
  let Ω := eshelbyEllipsoidRegion a
  have hP : ContDiff ℝ 1 P := ellipsoid_deficit_contDiff a
  have hp : LocallyLipschitz p := hP.locallyLipschitz.const_max 0
  have hc : ContDiff ℝ 1 c := by
    let e : Position ≃L[ℝ] (Fin 3 → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
    change ContDiff ℝ 1 (fun y : Position => e y i)
    fun_prop
  have hM (y : Position) : y ∈ Ω ↔ 0 ≤ P y := by
    change eshelbyConfocalLevel a (ofLp y) 0 ≤ 1 ↔ 0 ≤ 1 - eshelbyConfocalLevel a (ofLp y) 0
    exact sub_nonneg.symm
  have hPz (y : Position) (hy : y ∉ Ω) : p y = 0 :=
    max_eq_left (not_le.mp (mt (hM y).mpr hy)).le
  have hCont (y : Position) : Continuous (fun t : ℝ => P (y + t • b)) :=
    hP.continuous.comp (by fun_prop)
  have hGe (y : Position) (hy : 0 < P y) :
      ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = P (y + t • b) := by
    have hs : ∀ᶠ t : ℝ in 𝓝 0, P (y + t • b) ∈ Ioi 0 :=
      (hCont y).continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by simpa using hy))
    exact hs.mono fun t ht => max_eq_right ht.le
  have hLt (y : Position) (hy : P y < 0) :
      ∀ᶠ t : ℝ in 𝓝 0, P (y + t • b) < 0 := by
    have hy' : P (y + (0 : ℝ) • b) < 0 := by simpa only [zero_smul, add_zero] using hy
    exact (hCont y).continuousAt.preimage_mem_nhds (Iio_mem_nhds hy')
  have hDX (y : Position) : HasDerivAt (fun t : ℝ => P (y + t • b))
      (-(2 / a i ^ 2) * c y) 0 := ellipsoid_deficit_hasDerivAt a y i
  have hDC (y : Position) : HasDerivAt (fun t : ℝ => c (y + t • b)) 1 0 := by
    simpa only [Pi.single_eq_same] using ellipsoid_coordinate_hasDerivAt y i i
  have hClip (y : Position) (hy : y ∈ eshelbyEllipsoidRegion a) : p y = P y :=
    max_eq_right ((hM y).mp hy)
  have hPzero (y : Position) (hy : P y < 0) : ∀ᶠ t : ℝ in 𝓝 0, p (y + t • b) = 0 :=
    (hLt y hy).mono fun _ ht => max_eq_left ht.le
  exact ⟨ellipsoid_density_moment_first a ha x b i P p c rfl hp hClip hPz hGe hPzero hDX hc.continuous,
    ellipsoid_density_moment_square a ha x b i P p c rfl hp hClip hPz hGe hPzero hDX hP.continuous hc.continuous,
    ellipsoid_density_moment_coordinate a ha x b i P p c rfl hp hClip hPz hGe hPzero hDX hP.continuous hc hDC⟩

end Coelestis.Elasticity
