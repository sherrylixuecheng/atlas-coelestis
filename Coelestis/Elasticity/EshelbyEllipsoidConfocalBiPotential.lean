import Coelestis.Elasticity.EshelbyEllipsoidDensityMoments
import Coelestis.Elasticity.EshelbyEllipsoidBiPotential

/-!
# EA-14 · Global confocal representation of the ellipsoid radius potential

The Euclidean radius volume potential can be written throughout space
using the actual Newtonian confocal potentials for density powers zero,
one, and two. The first and second coordinate derivatives of the weighted
potentials provide the coordinate-weighted Newtonian moments. The
expression retains the moving cutoff in the exterior.
See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

/-- The radius volume potential expressed in terms of derivatives of the actual weighted confocal potentials. -/
noncomputable def eshelbyEllipsoidConfocalBiPotential (a : Fin 3 → ℝ) (x : Position) : ℝ :=
  let Q := fun m (y : Position) => eshelbyWeightedConfocalPotential a (ofLp y) m
  let b := fun i : Fin 3 => (toLp 2 (Pi.single i (1 : ℝ)) : Position)
  let C := -(1 / 2 : ℝ)
  C * (‖x‖ ^ 2 * Q 0 x +
    ∑ i : Fin 3, (a i ^ 2 * ofLp x i * deriv (fun t : ℝ => Q 1 (x + t • b i)) 0 +
      (a i ^ 4 / 8) * deriv (deriv (fun t : ℝ => Q 2 (x + t • b i))) 0 +
      (a i ^ 2 / 2) * Q 1 x))

private theorem ellipsoid_density_weighted (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (m : ℕ) (hm : 0 < m) (x : Position) :
    eshelbyEllipsoidDensityPotential a (fun y => eshelbyEllipsoidDeficit a y ^ m) x =
      eshelbyWeightedConfocalPotential a (ofLp x) m := by
  let Ω := eshelbyEllipsoidRegion a
  have hmΩ := (isCompact_eshelby_ellipsoid_region a ha).isClosed.measurableSet
  have hVol := eshelby_weighted_confocal_eq_newtonian_volume a ha m hm x
  rw [hVol]
  unfold eshelbyEllipsoidDensityPotential
  congr 1
  rw [← integral_indicator hmΩ]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hMem : y ∈ Ω ↔ 0 ≤ eshelbyEllipsoidDeficit a y := by
    change eshelbyConfocalLevel a (ofLp y) 0 ≤ 1 ↔ 0 ≤ 1 - eshelbyConfocalLevel a (ofLp y) 0
    exact sub_nonneg.symm
  by_cases hy : y ∈ Ω
  · have hDef : 0 ≤ eshelbyEllipsoidDeficit a y := hMem.mp hy
    rw [indicator_of_mem hy]
    change eshelbyEllipsoidDeficit a y ^ m * ‖x - y‖⁻¹ =
      max 0 (eshelbyEllipsoidDeficit a y) ^ m * ‖x - y‖⁻¹
    rw [max_eq_right hDef]
  · rw [indicator_of_notMem hy]
    change 0 = max 0 (eshelbyEllipsoidDeficit a y) ^ m * ‖x - y‖⁻¹
    have hDef := (not_le.mp (mt hMem.mpr hy)).le
    rw [max_eq_left hDef, zero_pow hm.ne', zero_mul]

private theorem ellipsoid_norm_sq (y : Position) : ‖y‖ ^ 2 = ∑ i, ofLp y i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖ofLp y i‖)]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem ellipsoid_radius_sq_expansion (x y : Position) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ∑ i : Fin 3, ((-2 * ofLp x i) * ofLp y i + ofLp y i ^ 2) := by
  rw [ellipsoid_norm_sq (x - y), ellipsoid_norm_sq x, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ofLp_sub, Pi.sub_apply]
  ring

private theorem ellipsoid_bipotential_moments (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (x : Position) :
    let U := eshelbyEllipsoidDensityPotential a
    eshelbyEllipsoidBiPotential a x =
      -(1 / 2 : ℝ) * (‖x‖ ^ 2 * U (fun _ => 1) x +
        ∑ i : Fin 3, ((-2 * ofLp x i) * U (fun y => ofLp y i) x + U (fun y => ofLp y i ^ 2) x)) := by
  let Ω := eshelbyEllipsoidRegion a
  let C := (4 * Real.pi)⁻¹
  let k (y : Position) := ‖x - y‖⁻¹
  let c (y : Position) (i : Fin 3) := ofLp y i
  let J (i : Fin 3) (y : Position) := (-2 * c x i) * c y i + c y i ^ 2
  have hΩ := isCompact_eshelby_ellipsoid_region a ha
  have hK : IntegrableOn k Ω := by
    simpa only [k, norm_sub_rev] using (locallyIntegrable_inv_norm_sub x).integrableOn_isCompact hΩ
  let e : Position ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hc (i : Fin 3) : Continuous (fun y => c y i) := (continuous_apply i).comp e.continuous
  have hI (F : Position → ℝ) (hF : Continuous F) : IntegrableOn (fun y => F y * k y) Ω :=
    IntegrableOn.continuousOn_mul hF.continuousOn hK hΩ
  have hJ (i : Fin 3) : Continuous (J i) :=
    ((hc i).const_mul (-2 * c x i)).add ((hc i).pow 2)
  have hSep : (∫ y in Ω, ‖x - y‖) =
      ‖x‖ ^ 2 * (∫ y in Ω, k y) +
      ∑ i : Fin 3, ((-2 * c x i) * (∫ y in Ω, c y i * k y) + ∫ y in Ω, c y i ^ 2 * k y) := by
    calc
      _ = ∫ y in Ω, (‖x‖ ^ 2 + ∑ i : Fin 3, J i y) * k y := by
        apply integral_congr_ae
        refine Eventually.of_forall fun y => ?_
        change ‖x - y‖ = (‖x‖ ^ 2 +
          ∑ i : Fin 3, ((-2 * ofLp x i) * ofLp y i + ofLp y i ^ 2)) * k y
        rw [← ellipsoid_radius_sq_expansion x y]
        by_cases hd : ‖x - y‖ = 0
        · simp [k, hd]
        · change ‖x - y‖ = ‖x - y‖ ^ 2 * ‖x - y‖⁻¹
          field_simp
      _ = _ := by
        simp_rw [add_mul, Finset.sum_mul]
        rw [integral_add (hK.const_mul _) (integrable_finsetSum _ fun i _ => hI (J i) (hJ i)),
          integral_const_mul, integral_finsetSum _ (fun i _ => hI (J i) (hJ i))]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [J, add_mul]
        simp_rw [mul_assoc (-2 * c x i)]
        have hA : IntegrableOn (fun y => (-2 * c x i) * (c y i * k y)) Ω :=
          (hI _ (hc i)).const_mul _
        have hB : IntegrableOn (fun y => c y i ^ 2 * k y) Ω := hI _ ((hc i).pow 2)
        rw [integral_add hA hB, integral_const_mul]
  change -(8 * Real.pi)⁻¹ * (∫ y in Ω, ‖x - y‖) = _
  rw [hSep]
  unfold eshelbyEllipsoidDensityPotential
  simp only [one_mul]
  have hScale : (∑ i : Fin 3, ((-2 * c x i) * (C * ∫ y in Ω, c y i * k y) +
      C * ∫ y in Ω, c y i ^ 2 * k y)) =
      C * ∑ i : Fin 3, ((-2 * c x i) * (∫ y in Ω, c y i * k y) + ∫ y in Ω, c y i ^ 2 * k y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_add, mul_left_comm (-2 * c x i) C]
  change _ = -(1 / 2 : ℝ) * (‖x‖ ^ 2 * (C * ∫ y in Ω, k y) + _)
  rw [hScale, mul_left_comm (‖x‖ ^ 2) C, ← mul_add C]
  have hConst : -(8 * Real.pi)⁻¹ = -(1 / 2 : ℝ) * C := by
    unfold C
    field_simp [Real.pi_ne_zero]
    ring
  rw [hConst, mul_assoc]

set_option maxHeartbeats 750000 in
/-- At every field point the actual radius volume potential equals its moving-cutoff confocal expression. -/
theorem eshelby_ellipsoid_bipotential_eq_confocal (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Position) :
    eshelbyEllipsoidBiPotential a x = eshelbyEllipsoidConfocalBiPotential a x := by
  let U := eshelbyEllipsoidDensityPotential a
  let P := eshelbyEllipsoidDeficit a
  let Q := fun m (y : Position) => eshelbyWeightedConfocalPotential a (ofLp y) m
  let b := fun i : Fin 3 => (toLp 2 (Pi.single i (1 : ℝ)) : Position)
  let c := fun i (y : Position) => ofLp y i
  have h0 : U (fun _ => 1) x = Q 0 x := by
    rw [show U (fun _ => 1) x = eshelbyEllipsoidConfocalPotential a (ofLp x) by
      rw [eshelby_ellipsoid_confocal_eq_newtonian_volume a ha x]
      simp only [U, eshelbyEllipsoidDensityPotential, one_mul]]
    unfold Q eshelbyEllipsoidConfocalPotential eshelbyWeightedConfocalPotential eshelbyFixedWeightedConfocalPotential
    norm_num [eshelbyConfocalDeficit]
  have h1 : U P x = Q 1 x := by
    simpa only [pow_one] using ellipsoid_density_weighted a ha 1 (by decide) x
  have hLinear (i : Fin 3) :
      (-2 * c i x) * U (c i) x = a i ^ 2 * c i x * deriv (fun t : ℝ => Q 1 (x + t • b i)) 0 := by
    have hEq : (fun t : ℝ => Q 1 (x + t • b i)) = (fun t => U P (x + t • b i)) :=
      funext fun t => by simpa only [pow_one] using (ellipsoid_density_weighted a ha 1 (by decide) (x + t • b i)).symm
    have hD : deriv (fun t : ℝ => U P (x + t • b i)) 0 = -(2 / a i ^ 2) * U (c i) x :=
      (eshelby_ellipsoid_density_moment_derivatives a ha x i).1.deriv
    rw [hEq, hD]
    field_simp [(ha i).ne'] <;> ring
  have hQuadratic (i : Fin 3) :
      U (fun y => c i y ^ 2) x =
        (a i ^ 4 / 8) * deriv (deriv (fun t : ℝ => Q 2 (x + t • b i))) 0 + (a i ^ 2 / 2) * Q 1 x := by
    let V (t : ℝ) := U (fun y => P y ^ 2) (x + t • b i)
    let J (t : ℝ) := U (fun y => P y * c i y) (x + t • b i)
    have hEq : (fun t : ℝ => Q 2 (x + t • b i)) = V :=
      funext fun t => (ellipsoid_density_weighted a ha 2 (by decide) (x + t • b i)).symm
    have hD (t : ℝ) : deriv V t = -(4 / a i ^ 2) * J t := by
      have hA : HasDerivAt (fun s : ℝ => U (fun y => P y ^ 2) (x + t • b i + s • b i))
          (-(4 / a i ^ 2) * J t) 0 := (eshelby_ellipsoid_density_moment_derivatives a ha (x + t • b i) i).2.1
      have hT : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hh := hA.comp_of_eq t hT (sub_self t).symm
      have hFun : ((fun s : ℝ => U (fun y => P y ^ 2) (x + t • b i + s • b i)) ∘
          (fun s : ℝ => s - t)) = V := by
        funext s
        change U (fun y => P y ^ 2) (x + t • b i + (s - t) • b i) = U (fun y => P y ^ 2) (x + s • b i)
        rw [sub_smul]
        congr 1
        abel
      simpa only [hFun, mul_one] using hh.deriv
    have hDD : deriv (deriv V) 0 =
        -(4 / a i ^ 2) * (U P x - (2 / a i ^ 2) * U (fun y => c i y ^ 2) x) := by
      rw [show deriv V = fun t => -(4 / a i ^ 2) * J t from funext hD]
      exact ((eshelby_ellipsoid_density_moment_derivatives a ha x i).2.2.const_mul _).deriv
    rw [hEq, hDD, ← h1]
    field_simp [(ha i).ne'] <;> ring
  have hSum :
      (∑ i : Fin 3, ((-2 * c i x) * U (c i) x + U (fun y => c i y ^ 2) x)) =
        ∑ i : Fin 3, (a i ^ 2 * c i x * deriv (fun t : ℝ => Q 1 (x + t • b i)) 0 +
          (a i ^ 4 / 8) * deriv (deriv (fun t : ℝ => Q 2 (x + t • b i))) 0 +
          (a i ^ 2 / 2) * Q 1 x) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change (-2 * c i x) * U (c i) x + U (fun y => c i y ^ 2) x = _
    rw [hLinear i, hQuadratic i]
    ring
  rw [ellipsoid_bipotential_moments a ha x]
  unfold eshelbyEllipsoidConfocalBiPotential
  change -(1 / 2 : ℝ) * (‖x‖ ^ 2 * U (fun _ => 1) x +
    ∑ i : Fin 3, ((-2 * c i x) * U (c i) x + U (fun y => c i y ^ 2) x)) = _
  rw [h0, hSum]

end Coelestis.Elasticity
