import Coelestis.Embedding.FrozenDensityContinuumEuler

/-! A unit-number continuum witness and a direct embedding-potential check for EM-08. -/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter MeasureTheory Set
open scoped ContDiff

private noncomputable def cell : Set FrozenPosition := Metric.ball 0 1

private noncomputable def cellDensity : FrozenPosition → ℝ :=
  cell.indicator (fun _ => ((volume : Measure FrozenPosition).real cell)⁻¹)

private theorem cellDensity_integrable : Integrable cellDensity := by
  exact integrable_indicator_iff measurableSet_ball |>.mpr
    (integrableOn_const (measure_ball_lt_top (μ := (volume : Measure FrozenPosition))).ne)

private theorem cellDensity_number : (∫ x, cellDensity x) = 1 := by
  have hFinite : (volume : Measure FrozenPosition) cell ≠ ⊤ :=
    (measure_ball_lt_top (μ := (volume : Measure FrozenPosition))).ne
  have hPos : 0 < (volume : Measure FrozenPosition) cell :=
    Metric.measure_ball_pos _ _ zero_lt_one
  have hReal : ((volume : Measure FrozenPosition).real cell) ≠ 0 :=
    (ENNReal.toReal_pos hPos.ne' hFinite).ne'
  have hCell : MeasurableSet cell := measurableSet_ball
  rw [cellDensity, integral_indicator hCell, setIntegral_const, smul_eq_mul, mul_comm,
    inv_mul_cancel₀ hReal]

/-- A density supported on a ball minimizes the constant-potential energy at unit number.
Every admissible relative derivative is zero, and the Euler potential is three on the ball. -/
example :
    ∃ μ : ℝ, ∀ᵐ x, 0 < cellDensity x →
      (fun _ : FrozenPosition => 3) x = μ := by
  let F := fun _ : FrozenPosition → ℝ => (0 : ℝ)
  let C := fun ρ : FrozenPosition → ℝ => 3 * ∫ x, ρ x
  let v : FrozenPosition → ℝ := fun _ => 3
  have ha : cellDensity ∈ frozenContinuumAdmissible univ 1 := by
    refine ⟨mem_univ _, cellDensity_integrable, ae_of_all _ (fun x => ?_), cellDensity_number⟩
    unfold cellDensity
    exact indicator_nonneg (fun _ _ => inv_nonneg.mpr ENNReal.toReal_nonneg) _
  have hDC : frozenRelativeFirstVariation cellDensity C (cellDensity + 0) (v + 0 + 0 + 0) := by
    intro φ hφ hc hn
    have hProd : Integrable (fun x => φ x * cellDensity x) volume := by
      simpa only [smul_eq_mul] using
        (cellDensity_integrable.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (𝕜 := ℝ) hφ.continuous hc)
    have hEq : (fun t : ℝ => C (cellDensity + 0 + t • (φ * cellDensity))) = fun _ => 3 := by
      funext t
      simp only [C, add_zero, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      rw [integral_add cellDensity_integrable (hProd.const_mul t), integral_const_mul]
      rw [cellDensity_number, hn, mul_zero, add_zero, mul_one]
    rw [hEq]
    have hDerivative : (∫ x, φ x * (cellDensity x * (v + 0 + 0 + 0) x)) = 0 := by
      simp only [add_zero, v]
      simp_rw [← mul_assoc, integral_mul_const, hn, zero_mul]
    rw [hDerivative]
    exact hasDerivAt_const 0 3
  have hDF : frozenRelativeFirstVariation cellDensity F (cellDensity + 0) 0 := by
    intro φ _ _ _
    simpa [F] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hClassicalInt : LocallyIntegrable (fun x => cellDensity x * (v + 0 + 0 + 0) x) volume := by
    simpa only [add_zero, v] using (cellDensity_integrable.mul_const 3).locallyIntegrable
  obtain ⟨μ, hμ⟩ := frozen_density_continuum_euler univ F F C cellDensity 0
    0 0 0 0 v 0 0 0 1 ha zero_lt_one (fun _ _ _ _ => Eventually.of_forall fun _ => mem_univ _)
    (fun z hz => by
      simp only [F, C, add_zero, zero_add, cellDensity_number, hz.2.2.2, le_refl])
    hDF hDF
    hDC (by simpa using locallyIntegrable_zero (ε'' := ℝ))
    (by simpa using locallyIntegrable_zero (ε'' := ℝ)) hClassicalInt
  refine ⟨μ, ?_⟩
  simpa [frozenContinuumEmbeddingPotential, v] using hμ

example (x : FrozenPosition) :
    frozenContinuumEmbeddingPotential 3 5 19 11 7 2 x = -5 := by
  norm_num [frozenContinuumEmbeddingPotential]

end Coelestis.Embedding
