import Coelestis.GeneralRelativity.QuadrupoleRadiation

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
