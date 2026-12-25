import Coelestis.ParticlePhysics.AxialAnomalyTorusCellL2

/-!
# Tests for the cell realization of the magnetic-torus `L²` space (PP-10)

* Known answer: on the field-free unit torus (`K = 0`, `Lₓ = L_y = 1`) the constant spinor
  `(1, 0)` restricts to a cell field of norm `1` (the cell area), and its upper component is
  `1` almost everywhere on the cell.
* Witness: the unit torus with one flux quantum (`K = 2π`, `N = 1`) satisfies the flux
  condition, so the completion is onto `L²(cell)²`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics MeasureTheory

instance cellL2FactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The constant function `1` on the field-free unit torus. -/
noncomputable def cellConstOne : torusSmooth 0 1 1 :=
  ⟨fun _ _ => 1, contDiff_const, fun _ _ => rfl, fun _ _ => by simp⟩

/-- The constant spinor `(1, 0)`. -/
noncomputable def cellConstSpinor : TorusL2 0 1 1 :=
  ((cellConstOne, 0) : TorusSpinor 0 1 1)

lemma cellConstSpinor_inner :
    spinorInner (K := 0) (Lx := 1) (Ly := 1) cellConstSpinor cellConstSpinor = 1 := by
  change spinorInner ((cellConstOne, 0) : TorusSpinor 0 1 1) (cellConstOne, 0) = 1
  rw [spinorInner_self]
  have h : ∀ p : ℝ × ℝ, ‖((cellConstOne, 0) : TorusSpinor 0 1 1).1.1 p.1 p.2‖ ^ 2 +
      ‖((cellConstOne, 0) : TorusSpinor 0 1 1).2.1 p.1 p.2‖ ^ 2 = 1 := fun p => by
    simp [cellConstOne]
  simp only [h, setIntegral_const, smul_eq_mul, mul_one]
  rw [torusCell, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-- Known answer: the restriction of `(1, 0)` to the unit cell has norm `1`. -/
example : ‖cellEmbed 0 1 1 cellConstSpinor‖ = 1 := by
  rw [LinearIsometry.norm_map, norm_eq_sqrt_re_inner (𝕜 := ℂ), torusL2_inner_def,
    cellConstSpinor_inner]
  simp

/-- Known answer: the upper component of the restriction is `1` almost everywhere. -/
example : ((cellEmbed 0 1 1 cellConstSpinor 0 : Lp ℂ 2 _) : ℝ × ℝ → ℂ)
    =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (torusCell 1 1)] fun _ => 1 :=
  (cellEmbed_coeFn 0 1 1 cellConstSpinor).1

lemma cellL2_unit_flux : 2 * Real.pi * 1 * 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by
  push_cast; ring

/-- Witness: one flux quantum on the unit torus; the completion is all of `L²(cell)²`. -/
example : Function.Surjective (cellEmbedCompletion (2 * Real.pi) 1 1) :=
  cellEmbedCompletion_surjective 1 cellL2_unit_flux

end CoelestisTest.ParticlePhysics
