import Coelestis.GeneralRelativity.QuadrupoleRadiation
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for GR-09 · Quadrupole radiation

The moment assumptions have a finite witness using the three axes and twelve
unit directions obtained from permutations and relative sign changes of
`(3/5, 4/5, 0)`. Check a plus-polarized tensor along the third axis and its
total luminosity when `G = c = r = 1`.
-/

namespace Coelestis.GeneralRelativity.Test
open Matrix

private def axisCoord (i j : Fin 3) : ℚ := if i = j then 1 else 0

private def obliqueCoord (i : Fin 6) (sign : Bool) (j : Fin 3) : ℚ :=
  let s : ℚ := if sign then 1 else -1
  ![![3/5, s * (4/5), 0], ![4/5, s * (3/5), 0],
    ![3/5, 0, s * (4/5)], ![4/5, 0, s * (3/5)],
    ![0, 3/5, s * (4/5)], ![0, 4/5, s * (3/5)]] i j

private theorem axis_unit : ∀ i, ∑ j, axisCoord i j ^ 2 = 1 := by decide +kernel
private theorem oblique_unit : ∀ i s, ∑ j, obliqueCoord i s j ^ 2 = 1 := by decide +kernel

private noncomputable def axis (i : Fin 3) : QuadrupoleDirection :=
  ⟨fun j => axisCoord i j, by
    change (∑ j, (axisCoord i j : ℝ) ^ 2) = 1
    exact_mod_cast axis_unit i⟩

private noncomputable def oblique (i : Fin 6) (sign : Bool) : QuadrupoleDirection :=
  ⟨fun j => obliqueCoord i sign j, by
    change (∑ j, (obliqueCoord i sign j : ℝ) ^ 2) = 1
    exact_mod_cast oblique_unit i sign⟩

private def axisWeight : ℚ := 19 / 432
private def obliqueWeight : ℚ := 125 / 1728

private noncomputable def sampleMean : (QuadrupoleDirection → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (axisWeight : ℝ) * (∑ i, f (axis i)) +
    (obliqueWeight : ℝ) * (∑ i, (f (oblique i true) + f (oblique i false)))
  map_add' f g := by
    have rearrange (i : Fin 6) :
        f (oblique i true) + g (oblique i true) + (f (oblique i false) + g (oblique i false)) =
          (f (oblique i true) + f (oblique i false)) + (g (oblique i true) + g (oblique i false)) :=
      add_add_add_comm _ _ _ _
    simp only [Pi.add_apply, rearrange, Finset.sum_add_distrib]
    ring
  map_smul' s f := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, ← Finset.mul_sum, RingHom.id_apply]
    ring

private theorem delta_cast (i j : Fin 3) : quadrupoleDelta i j = (axisCoord i j : ℝ) := by
  by_cases h : i = j <;> simp [quadrupoleDelta, Matrix.one_apply, axisCoord, h]

private theorem sampleSecond : ∀ i j,
    axisWeight * (∑ d, axisCoord d i * axisCoord d j) +
      obliqueWeight * (∑ d, (obliqueCoord d true i * obliqueCoord d true j +
        obliqueCoord d false i * obliqueCoord d false j)) =
      axisCoord i j / 3 := by decide +kernel

private theorem sampleFourth : ∀ i j k l,
    axisWeight * (∑ d, axisCoord d i * axisCoord d j * axisCoord d k * axisCoord d l) +
      obliqueWeight * (∑ d,
        (obliqueCoord d true i * obliqueCoord d true j * obliqueCoord d true k * obliqueCoord d true l +
          obliqueCoord d false i * obliqueCoord d false j * obliqueCoord d false k *
            obliqueCoord d false l)) =
      (axisCoord i j * axisCoord k l + axisCoord i k * axisCoord j l +
        axisCoord i l * axisCoord j k) / 15 := by decide +kernel

private theorem sampleMoments : QuadrupoleAngularMoments sampleMean := by
  constructor
  · norm_num [sampleMean, axisWeight, obliqueWeight, Fin.sum_univ_three, Fin.sum_univ_six]
  · intro i j
    simp only [sampleMean, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
      quadrupoleCoord, axis, oblique, delta_cast]
    exact_mod_cast sampleSecond i j
  · intro i j k l
    simp only [sampleMean, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
      quadrupoleCoord, axis, oblique, delta_cast]
    exact_mod_cast sampleFourth i j k l

private def plusTensor : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

example : quadrupoleTT (axis 2) plusTensor = plusTensor := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadrupoleTT, quadrupoleTransverse, plusTensor, axis, axisCoord, vecMulVec_apply,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, trace]

/-- All physical parameter and angular-moment hypotheses hold for a nonzero source. -/
example : 4 * Real.pi * (1 : ℝ) ^ 2 * sampleMean (quadrupoleFlux 1 1 1 plusTensor) = 2 / 5 := by
  rw [einsteinQuadrupolePower 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    sampleMean sampleMoments plusTensor
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [plusTensor])
    (by norm_num [trace, plusTensor, Fin.sum_univ_three])]
  norm_num [trace, Matrix.mul_apply, plusTensor, Fin.sum_univ_three]

end Coelestis.GeneralRelativity.Test

-- ==== appended: R-GR09-GR20-NE07 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### Tests for GR-09.3–GR-09.6 (isotropic law of directions)

3. **The hypotheses can hold together**: the radial projection of the standard Gaussian on `ℝ³`
   (the normalized surface measure on the unit sphere) is a probability law of directions
   invariant under every orthogonal matrix.
4. **Known answers**: for that law `⟨n₀²⟩ = 1/3`, `⟨n₀⁴⟩ = 1/5`, `⟨n₀² n₁²⟩ = 1/15`; the
   plus-polarized tensor `diag(1, −1, 0)` has `∫ tr((Aᵀᵀ)²) dΩ/(4π) = 4/5` and luminosity `2/5`
   for `G = c = r = 1`.
Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.GeneralRelativity.IsoTest

open MeasureTheory ProbabilityTheory Matrix Coelestis.GeneralRelativity

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma orth_sumsq {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ orthogonalGroup (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : ∑ i, (O *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  have h1 : Oᵀ * O = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
  have h2 : (O *ᵥ x) ⬝ᵥ (O *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h1, one_mulVec]
  simpa only [dotProduct, pow_two] using h2

/-- The orthogonal matrix `O` as a linear isometry of `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def orthLin (O : Matrix (Fin 3) (Fin 3) ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (O *ᵥ WithLp.ofLp x)
  map_add' x y := by simp [mulVec_add]
  map_smul' c x := by simp [mulVec_smul]

private lemma orthLin_norm {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ orthogonalGroup (Fin 3) ℝ)
    (x : E3) : ‖orthLin O x‖ = ‖x‖ := by
  have h := orth_sumsq hO (WithLp.ofLp x)
  have hsq : ‖orthLin O x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [orthLin] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private noncomputable def orthIso (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : O ∈ orthogonalGroup (Fin 3) ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨orthLin O, orthLin_norm hO⟩ rfl

/-- Radial projection to a unit direction, with the junk value `e₀` at the origin. -/
private noncomputable def toDir (x : E3) : Fin 3 → ℝ :=
  if x = 0 then ![1, 0, 0] else fun i => x i / ‖x‖

private lemma toDir_unit (x : E3) : ∑ i, toDir x i ^ 2 = 1 := by
  unfold toDir
  split_ifs with h
  · simp [Fin.sum_univ_three]
  · have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 h
    simp_rw [div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq]
    field_simp

private lemma measurable_toDir : Measurable toDir := by
  unfold toDir
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact Measurable.of_eval fun i => by fun_prop

private noncomputable def dirMap (x : E3) : QuadrupoleDirection := ⟨toDir x, toDir_unit x⟩

private lemma measurable_dirMap : Measurable dirMap := measurable_toDir.subtype_mk

/-- The normalized surface measure on the unit sphere, as the radial projection of the standard
Gaussian. -/
private noncomputable def isoLaw : Measure QuadrupoleDirection := (stdGaussian E3).map dirMap

private instance : IsProbabilityMeasure isoLaw := by
  rw [isoLaw]; infer_instance

private lemma stdGaussian_zero : stdGaussian E3 {0} = 0 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' {0} = Set.univ.pi fun _ => {0} := by
    ext x; simp [funext_iff]
  rw [hpre, Measure.pi_pi]
  have h0 : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  simp [h0]

/-- Test 3: the projected Gaussian is isotropic. -/
private lemma isoLaw_isotropic : QuadrupoleIsotropic isoLaw := by
  intro O hO
  set U := orthIso O hO
  have hU : ∀ x : E3, U x = WithLp.toLp 2 (O *ᵥ WithLp.ofLp x) := fun x => rfl
  have hmO : Measurable (fun v : Fin 3 → ℝ => O *ᵥ v) := by
    refine (continuous_pi fun i => ?_).measurable
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    fun_prop
  have hm1 : Measurable (fun n : QuadrupoleDirection => O *ᵥ n.1) :=
    hmO.comp measurable_subtypeVal
  have hm2 : Measurable (fun n : QuadrupoleDirection => n.1) := measurable_subtypeVal
  rw [isoLaw, Measure.map_map hm1 measurable_dirMap, Measure.map_map hm2 measurable_dirMap]
  have hne : ∀ᵐ x ∂(stdGaussian E3), x ≠ 0 := by
    rw [ae_iff]; simpa using stdGaussian_zero
  have hae : ((fun n : QuadrupoleDirection => O *ᵥ n.1) ∘ dirMap) =ᵐ[stdGaussian E3]
      toDir ∘ U := by
    filter_upwards [hne] with x hx
    have hUx : U x ≠ 0 := by
      intro h0
      apply hx
      have := U.norm_map x
      rw [h0, norm_zero] at this
      exact norm_eq_zero.1 this.symm
    have hnorm : ‖U x‖ = ‖x‖ := U.norm_map x
    simp only [Function.comp_apply, dirMap, toDir, if_neg hx, if_neg hUx, hnorm]
    funext i
    rw [hU]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
  rw [Measure.map_congr hae, ← Measure.map_map measurable_toDir U.continuous.measurable,
    stdGaussian_map U]
  rfl

private def plusTensor : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

/-- Test 4a: isotropic moments of the surface measure. -/
example : ∫ n, n.1 0 * n.1 0 ∂isoLaw = 1 / 3 ∧ ∫ n, n.1 0 ^ 2 * n.1 0 ^ 2 ∂isoLaw = 1 / 5 ∧
    ∫ n, n.1 0 ^ 2 * n.1 1 ^ 2 ∂isoLaw = 1 / 15 := by
  refine ⟨?_, (quadrupoleIsotropic_fourth isoLaw_isotropic).1 0,
    (quadrupoleIsotropic_fourth isoLaw_isotropic).2 0 1 (by decide)⟩
  rw [quadrupoleIsotropic_second isoLaw_isotropic]
  simp [quadrupoleDelta]

/-- Test 4b: the plus polarization averaged over the sphere. -/
example : ∫ n, trace (quadrupoleTT n plusTensor * quadrupoleTT n plusTensor) ∂isoLaw = 4 / 5 := by
  rw [quadrupoleTT_isotropic_mean_sq isoLaw isoLaw_isotropic plusTensor
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [plusTensor])
    (by norm_num [trace, plusTensor, Fin.sum_univ_three])]
  norm_num [trace, Matrix.mul_apply, plusTensor, Fin.sum_univ_three]

/-- Test 4c: the luminosity for `G = c = r = 1` over the surface measure. -/
example : 4 * Real.pi * (1 : ℝ) ^ 2 * ∫ n, quadrupoleFlux 1 1 1 plusTensor n ∂isoLaw = 2 / 5 := by
  rw [einsteinQuadrupolePower_isotropic 1 1 1 one_pos one_pos one_pos isoLaw isoLaw_isotropic
    plusTensor (by ext i j; fin_cases i <;> fin_cases j <;> simp [plusTensor])
    (by norm_num [trace, plusTensor, Fin.sum_univ_three])]
  norm_num [trace, Matrix.mul_apply, plusTensor, Fin.sum_univ_three]

end Coelestis.GeneralRelativity.IsoTest
