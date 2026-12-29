import Coelestis.Elasticity.EshelbyKelvinScalarKernelJets
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# EA-14 · Local integrability of the differentiated scalar Kelvin kernels

The first Newtonian and third radius derivatives have at most an
inverse-square singularity at a source point. Three-dimensional radial
integration makes this singularity locally integrable. These estimates
justify splitting the actual Kelvin displacement volume integral over
an interior centered ball and its complement. The scalar normalization
is chosen for the isotropic Kelvin solution of Thomson,
DOI 10.1017/CBO9780511996009.038. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory Metric Set WithLp

namespace Coelestis.Elasticity

/-- The inverse-square singularity is locally integrable in three Euclidean dimensions. -/
theorem eshelby_inverse_square_locallyIntegrable (x : Position) :
    LocallyIntegrable (fun y : Position => ‖x - y‖⁻¹ ^ 2) := by
  intro y
  let R := ‖y - x‖ + 1
  refine ⟨ball x R, isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact lt_add_one _), ?_⟩
  have hBase : IntegrableOn (fun z : Position => ‖z‖⁻¹ ^ 2) (ball 0 R) := by
    apply (integrableOn_fun_norm_addHaar (volume : Measure Position) (f := fun ρ : ℝ => ρ⁻¹ ^ 2)
      (r := R)).mpr
    simp only [Position, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 R) :=
      continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    apply hOne.congr_fun _ measurableSet_Ioo
    intro t ht
    field_simp [(mem_Ioo.mp ht).1.ne']
  have hPre : (fun z : Position => z - x) ⁻¹' ball 0 R = ball x R := by
    ext z
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
  have hM := measurePreserving_sub_right (volume : Measure Position) x
  have hShift := (hM.integrableOn_comp_preimage (Homeomorph.subRight x).measurableEmbedding).mpr hBase
  rw [hPre] at hShift
  exact (integrableOn_congr_fun (fun z _ => by rw [Function.comp_apply, norm_sub_rev]) measurableSet_ball).mp hShift

private theorem eshelby_invRadius_position (z : Position) : kelvinInvRadius (ofLp z) = ‖z‖⁻¹ := by
  rw [EuclideanSpace.norm_eq]
  simp only [kelvinInvRadius, Real.norm_eq_abs, sq_abs]

private theorem eshelby_position_coordinate_bound (z : Position) (i : Fin 3) : ‖ofLp z i‖ ≤ ‖z‖ :=
  PiLp.norm_apply_le z i

private theorem eshelby_delta_norm_le_one (i j : Fin 3) :
    ‖((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i)‖ ≤ 1 := by
  by_cases h : i = j <;> simp [Pi.single_apply, h]

private theorem eshelby_newton_first_norm_bound (i : Fin 3) (z : Position) :
    ‖eshelbyKelvinNewtonFirst i (ofLp z)‖ ≤ |(4 * Real.pi)⁻¹| * ‖z‖⁻¹ ^ 2 := by
  by_cases h : z = 0
  · subst z
    simp [eshelbyKelvinNewtonFirst, eshelby_invRadius_position]
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have heq : ‖z‖ * ‖z‖⁻¹ ^ 3 = ‖z‖⁻¹ ^ 2 := by field_simp [hn] <;> ring
    have hi := eshelby_position_coordinate_bound z i
    simp only [eshelbyKelvinNewtonFirst, eshelby_invRadius_position, norm_mul, norm_neg, norm_pow,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
    rw [Real.norm_eq_abs ((4 * Real.pi)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hi (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) _)

set_option maxHeartbeats 650000 in
private theorem eshelby_radius_third_norm_bound (i j k : Fin 3) (z : Position) :
    ‖eshelbyKelvinRadiusThird i j k (ofLp z)‖ ≤ (6 * |(8 * Real.pi)⁻¹|) * ‖z‖⁻¹ ^ 2 := by
  by_cases hz : z = 0
  · subst z
    simp [eshelbyKelvinRadiusThird, eshelby_invRadius_position]
  let r := ‖z‖
  let w := r⁻¹
  let c (l : Fin 3) := ofLp z l
  let d (l m : Fin 3) := ((Pi.single m (1 : ℝ) : Fin 3 → ℝ) l)
  have hr : 0 ≤ r := norm_nonneg _
  have hr' : r ≠ 0 := norm_ne_zero_iff.mpr hz
  have hw : 0 ≤ w := inv_nonneg.mpr hr
  have hc (l : Fin 3) : ‖c l‖ ≤ r := eshelby_position_coordinate_bound z l
  have hd (l m : Fin 3) : ‖d l m‖ ≤ 1 := eshelby_delta_norm_le_one l m
  have hProd (l m n : Fin 3) : ‖d l m * c n‖ ≤ r := by
    rw [norm_mul, ← one_mul r]
    exact mul_le_mul (hd l m) (hc n) (norm_nonneg _) zero_le_one
  have hS : ‖d i j * c k + d i k * c j + d j k * c i‖ ≤ 3 * r := by
    calc
      _ ≤ ‖d i j * c k‖ + ‖d i k * c j‖ + ‖d j k * c i‖ :=
        (norm_add_le (d i j * c k + d i k * c j) (d j k * c i)).trans
          (add_le_add (norm_add_le (d i j * c k) (d i k * c j)) le_rfl)
      _ ≤ r + r + r := add_le_add (add_le_add (hProd i j k) (hProd i k j)) (hProd j k i)
      _ = _ := by ring
  have hC : ‖3 * c i * c j * c k‖ ≤ 3 * r ^ 3 := by
    simp only [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
    calc
      _ ≤ 3 * r * r * r :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hc i) (by norm_num)) (hc j)
          (norm_nonneg _) (by positivity)) (hc k) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hR3 : r * w ^ 3 = w ^ 2 := by unfold w; field_simp [hr'] <;> ring
  have hR5 : r ^ 3 * w ^ 5 = w ^ 2 := by unfold w; field_simp [hr'] <;> ring
  unfold eshelbyKelvinRadiusThird
  rw [eshelby_invRadius_position]
  change ‖-(8 * Real.pi)⁻¹ * (-(d i j * c k + d i k * c j + d j k * c i) * w ^ 3 +
    3 * c i * c j * c k * w ^ 5)‖ ≤ (6 * |(8 * Real.pi)⁻¹|) * w ^ 2
  rw [norm_mul, norm_neg, Real.norm_eq_abs]
  calc
    _ ≤ |(8 * Real.pi)⁻¹| * (‖-(d i j * c k + d i k * c j + d j k * c i) * w ^ 3‖ +
        ‖3 * c i * c j * c k * w ^ 5‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |(8 * Real.pi)⁻¹| * ((3 * r) * w ^ 3 + (3 * r ^ 3) * w ^ 5) := by
      simp only [norm_mul, norm_neg, norm_pow, Real.norm_of_nonneg hw]
      simp only [norm_mul] at hC
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hS (pow_nonneg hw _))
          (mul_le_mul_of_nonneg_right hC (pow_nonneg hw _))) (abs_nonneg _)
    _ = _ := by rw [mul_assoc 3 r, mul_assoc 3 (r ^ 3), hR3, hR5]; ring

/-- The first Newtonian and third radius derivative kernels are locally volume-integrable. -/
theorem eshelby_kelvin_odd_scalar_jets_locallyIntegrable (x : Position) (i j k : Fin 3) :
    LocallyIntegrable (fun y => eshelbyKelvinNewtonFirst i (ofLp (x - y))) ∧
      LocallyIntegrable (fun y => eshelbyKelvinRadiusThird i j k (ofLp (x - y))) := by
  have hBase := eshelby_inverse_square_locallyIntegrable x
  have hW : Measurable (fun y : Position => kelvinInvRadius (ofLp (x - y))) := by
    simp_rw [eshelby_invRadius_position]
    exact (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv
  have hC (l : Fin 3) : Continuous (fun y : Position => ofLp (x - y) l) :=
    (continuous_apply l).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_const.sub continuous_id))
  constructor
  · have hDom : LocallyIntegrable (fun y : Position => |(4 * Real.pi)⁻¹| * ‖x - y‖⁻¹ ^ 2) := by
      change LocallyIntegrable ((|(4 * Real.pi)⁻¹| : ℝ) • fun y : Position => ‖x - y‖⁻¹ ^ 2)
      exact hBase.smul _
    refine hDom.mono (by
      unfold eshelbyKelvinNewtonFirst
      exact (measurable_const.mul ((hC i).measurable.neg.mul (hW.pow_const 3))).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact eshelby_newton_first_norm_bound i (x - y)
  · have hDom : LocallyIntegrable (fun y : Position => (6 * |(8 * Real.pi)⁻¹|) * ‖x - y‖⁻¹ ^ 2) := by
      change LocallyIntegrable (((6 * |(8 * Real.pi)⁻¹|) : ℝ) • fun y : Position => ‖x - y‖⁻¹ ^ 2)
      exact hBase.smul _
    refine hDom.mono (by
      unfold eshelbyKelvinRadiusThird
      fun_prop) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact eshelby_radius_third_norm_bound i j k (x - y)

end Coelestis.Elasticity
