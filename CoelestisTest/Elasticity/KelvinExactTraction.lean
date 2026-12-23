import Coelestis.Elasticity.KelvinExactTraction

set_option autoImplicit false

namespace Coelestis.Elasticity

private def axis (i : Fin 3) :
    {n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} :=
  ⟨fun k => if k = i then 1 else 0, by fin_cases i <;> norm_num [Fin.sum_univ_three]⟩

private noncomputable def axisMean :
    ({n : Fin 3 → ℝ // ∑ k, n k ^ 2 = 1} → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (f (axis 0) + f (axis 1) + f (axis 2)) / 3
  map_add' f g := by simp only [Pi.add_apply]; ring
  map_smul' c f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

-- Each Cartesian normal gives one component of the second moment.
example (F : Fin 3 → ℝ) (i : Fin 3) :
    4 * Real.pi * (1 : ℝ) ^ 2 *
      axisMean (fun n => kelvinSphereTraction 1 0 0 1 F n.val i) = -F i := by
  apply kelvin_sphere_actual_resultant 1 0 0 1 F (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) axisMean
  · norm_num [axisMean]
  · intro j
    fin_cases j <;> norm_num [axisMean, axis, dotProduct, Fin.sum_univ_three]

-- In the axial direction, ν = 0 gives the signed traction -1/(2π).
example : kelvinSphereTraction 1 0 0 1 (axis 0).val (axis 0).val 0 =
    -1 / (2 * Real.pi) := by
  rw [kelvin_sphere_traction_formula 1 0 0 1 _ _
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (axis 0).property]
  norm_num [axis, dotProduct, Fin.sum_univ_three] <;>
    field_simp [Real.pi_ne_zero] <;> ring

/-! ### EA-49: a witness for `kelvin_sphere_weighted_pole`

The angular measure `ω = (δ_{e₀} + δ_{e₁} + δ_{e₂})/3` on the three Cartesian unit vectors is
normalized, supported on the unit sphere and has the isotropic second moment
`∫ (n·F) nᵢ dω = Fᵢ/3`. With `K` the closed unit ball and the affine test `φ x = 1 + x₀`,
every hypothesis holds for an arbitrary force `F`. -/

open MeasureTheory Filter Topology

private def unitVec (i : Fin 3) : Fin 3 → ℝ := fun k => if k = i then 1 else 0

private noncomputable abbrev axisMeasure : Measure (Fin 3 → ℝ) :=
  (1 / 3 : NNReal) • (Measure.dirac (unitVec 0) + Measure.dirac (unitVec 1) +
    Measure.dirac (unitVec 2))

private lemma axisMeasure_integral (f : (Fin 3 → ℝ) → ℝ) :
    ∫ n, f n ∂axisMeasure = (f (unitVec 0) + f (unitVec 1) + f (unitVec 2)) / 3 := by
  rw [integral_smul_nnreal_measure, integral_add_measure, integral_add_measure,
    integral_dirac, integral_dirac, integral_dirac]
  · rw [NNReal.smul_def, smul_eq_mul]
    push_cast
    ring
  all_goals first
    | exact integrable_dirac enorm_lt_top
    | exact (integrable_dirac enorm_lt_top).add_measure (integrable_dirac enorm_lt_top)

private lemma axisMeasure_ae (p : (Fin 3 → ℝ) → Prop) (h₀ : p (unitVec 0))
    (h₁ : p (unitVec 1)) (h₂ : p (unitVec 2)) : ∀ᵐ n ∂axisMeasure, p n := by
  apply Measure.ae_smul_measure
  simp only [ae_add_measure_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [ae_dirac_eq] <;> exact Filter.eventually_pure.2 ‹_›

private lemma unitVec_mem (i : Fin 3) : unitVec i ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  by_cases hk : k = i <;> simp [unitVec, hk]

private lemma axisMeasure_restrict :
    axisMeasure.restrict (Metric.closedBall (0 : Fin 3 → ℝ) 1) = axisMeasure :=
  Measure.restrict_eq_self_of_ae_mem
    (axisMeasure_ae _ (unitVec_mem 0) (unitVec_mem 1) (unitVec_mem 2))

/-- Non-vacuity of `kelvin_sphere_weighted_pole` with a nonzero force and a non-constant test. -/
example (F : Fin 3 → ℝ) (i : Fin 3) :
    Tendsto (fun r : ℝ => ∫ n in Metric.closedBall (0 : Fin 3 → ℝ) 1, 4 * Real.pi * r ^ 2 *
      kelvinSphereTraction 1 0 0 r F n i * (1 + r * n 0) ∂axisMeasure)
      (𝓝[>] 0) (𝓝 (-F i * (1 + (0 : Fin 3 → ℝ) 0))) := by
  refine kelvin_sphere_weighted_pole 1 0 0 F (by norm_num) (by norm_num) (by norm_num)
    (Metric.closedBall 0 1) (isCompact_closedBall 0 1) axisMeasure ?_ ?_ ?_
    (fun x => 1 + x 0) (by fun_prop) i
  · rw [axisMeasure_restrict]
    apply axisMeasure_ae <;> simp [unitVec, Fin.sum_univ_three]
  · rw [axisMeasure_restrict, axisMeasure_integral]
    norm_num
  · intro j
    rw [axisMeasure_restrict, axisMeasure_integral]
    fin_cases j <;> simp [unitVec, dotProduct, Fin.sum_univ_three] <;> ring

end Coelestis.Elasticity
