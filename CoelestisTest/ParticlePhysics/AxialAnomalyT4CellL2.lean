import Coelestis.ParticlePhysics.AxialAnomalyT4CellL2

/-!
# Tests for the realization of `L²(T²) ⊗̂ L²(T²)` on the `T⁴` cell (PP-10)

* Known answers on the field-free unit tori (`K = 0`, all periods `1`), with the constant spinor
  `c = (1, 0)`: the product `c ⊗ c` is realized with norm `1` (Fubini: the cell volume); its
  `(0, 0)` component is `1` and its `(1, 0)` component is `0` almost everywhere on the cell.
* Witness: unit tori with one flux quantum per plane (`K = 2π`, `N = 1`) satisfy every
  hypothesis; the Hilbert tensor product is then all of `L²` of the cell, `D̸₄` is essentially
  self-adjoint there, and it has exactly one `L²` zero mode.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics MeasureTheory
open scoped TensorProduct

instance t4CellFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The constant function `1` on the field-free unit torus. -/
noncomputable def t4CellConstOne : torusSmooth 0 1 1 :=
  ⟨fun _ _ => 1, contDiff_const, fun _ _ => rfl, fun _ _ => by simp⟩

/-- The constant spinor `(1, 0)`. -/
noncomputable def t4CellConstSpinor : TorusL2 0 1 1 :=
  ((t4CellConstOne, 0) : TorusSpinor 0 1 1)

lemma t4CellConstSpinor_norm : ‖t4CellConstSpinor‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), torusL2_inner_def]
  change √(RCLike.re (spinorInner ((t4CellConstOne, 0) : TorusSpinor 0 1 1)
    (t4CellConstOne, 0))) = 1
  rw [spinorInner_self]
  have h : ∀ p : ℝ × ℝ, ‖((t4CellConstOne, 0) : TorusSpinor 0 1 1).1.1 p.1 p.2‖ ^ 2 +
      ‖((t4CellConstOne, 0) : TorusSpinor 0 1 1).2.1 p.1 p.2‖ ^ 2 = 1 := fun p => by
    simp [t4CellConstOne]
  simp only [h, setIntegral_const, smul_eq_mul, mul_one]
  rw [torusCell, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

set_option synthInstance.maxHeartbeats 400000 in
/-- Known answer (Fubini): `c ⊗ c` is realized on the unit `T⁴` cell with norm `1`. -/
example : ‖t4Embed 0 1 1 0 1 1 (t4CellConstSpinor ⊗ₜ t4CellConstSpinor)‖ = 1 := by
  rw [norm_t4Embed_tmul, t4CellConstSpinor_norm, one_mul]

set_option synthInstance.maxHeartbeats 400000 in
/-- Known answer: the `(0, 0)` component of the realization of `c ⊗ c` is `1` a.e. -/
example : ((t4Embed 0 1 1 0 1 1 (t4CellConstSpinor ⊗ₜ t4CellConstSpinor) (0, 0) :
      Lp ℂ 2 ((cellMeasure 1 1).prod (cellMeasure 1 1))) : (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    =ᵐ[(cellMeasure 1 1).prod (cellMeasure 1 1)] fun _ => 1 := by
  refine (t4Embed_coeFn _ (0, 0)).trans (Filter.Eventually.of_forall fun p => ?_)
  simp only [t4Field, funTensor_tmul]
  show (1 : ℂ) * 1 = 1
  norm_num

set_option synthInstance.maxHeartbeats 400000 in
/-- Known answer: the `(1, 0)` component of the realization of `c ⊗ c` vanishes a.e. -/
example : ((t4Embed 0 1 1 0 1 1 (t4CellConstSpinor ⊗ₜ t4CellConstSpinor) (1, 0) :
      Lp ℂ 2 ((cellMeasure 1 1).prod (cellMeasure 1 1))) : (ℝ × ℝ) × (ℝ × ℝ) → ℂ)
    =ᵐ[(cellMeasure 1 1).prod (cellMeasure 1 1)] fun _ => 0 := by
  refine (t4Embed_coeFn _ (1, 0)).trans (Filter.Eventually.of_forall fun p => ?_)
  simp only [t4Field, funTensor_tmul]
  show ((0 : torusSmooth 0 1 1) : ℝ → ℝ → ℂ) p.1.1 p.1.2 * 1 = 0
  simp

lemma t4Cell_unit_flux_int : 2 * Real.pi * 1 * 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
  push_cast; ring

lemma t4Cell_unit_flux_nat : 2 * Real.pi * 1 * 1 = 2 * Real.pi * ((1 : ℕ) : ℝ) := by
  push_cast; ring

set_option synthInstance.maxHeartbeats 400000 in
/-- Witness: with one flux quantum per plane the Hilbert tensor product is all of `L²` of the
unit `T⁴` cell. -/
example : Function.Surjective (t4EmbedCompletion (2 * Real.pi) 1 1 (2 * Real.pi) 1 1) :=
  t4EmbedCompletion_surjective 1 1 t4Cell_unit_flux_int t4Cell_unit_flux_int

set_option synthInstance.maxHeartbeats 400000 in
/-- Witness and known answer: on `L²` of the unit `T⁴` cell with one flux quantum per plane,
`D̸₄` is essentially self-adjoint and has exactly one zero mode. -/
example : (transportOp (dirac4 (l2Dirac (2 * Real.pi) 1 1) (l2Chirality (2 * Real.pi) 1 1)
        (l2Dirac (2 * Real.pi) 1 1)) (t4Embed (2 * Real.pi) 1 1 (2 * Real.pi) 1 1)).IsEssentiallySelfAdjoint ∧
    Module.finrank ℂ ((productZeroModes (l2Dirac (2 * Real.pi) 1 1)
      (l2Dirac (2 * Real.pi) 1 1)).map (t4Embed (2 * Real.pi) 1 1 (2 * Real.pi) 1 1).toLinearMap) = 1 := by
  obtain ⟨h1, -, h3⟩ := torus_four_dim_cell_zero_modes (K₁ := 2 * Real.pi) (K₂ := 2 * Real.pi)
    (L₀ := 1) (L₁ := 1) (L₂ := 1) (L₃ := 1) (by positivity) (by positivity) 1 1 one_pos one_pos
    t4Cell_unit_flux_nat t4Cell_unit_flux_nat
  exact ⟨h1, h3⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- Witness for the chirality statement: on the unit `T⁴` cell with one flux quantum per plane,
every product zero mode is fixed by `γ⁵₁ ⊗ γ⁵₂`. -/
example : ∀ w ∈ productZeroModes (l2Dirac (2 * Real.pi) 1 1) (l2Dirac (2 * Real.pi) 1 1),
    chirality4 (l2Chirality (2 * Real.pi) 1 1) (l2Chirality (2 * Real.pi) 1 1) w = w :=
  (torus_four_dim_cell_zero_modes_chiral (K₁ := 2 * Real.pi) (K₂ := 2 * Real.pi)
    (L₀ := 1) (L₁ := 1) (L₂ := 1) (L₃ := 1) (by positivity) (by positivity) 1 1 one_pos one_pos
    t4Cell_unit_flux_nat t4Cell_unit_flux_nat).2

end CoelestisTest.ParticlePhysics
