import Coelestis.ParticlePhysics.AxialAnomalyT4Realization

/-!
# Tests for the realization of the two-plane tensor product on `ℝ⁴` (PP-10)

* Known answer: on the field-free unit torus the constant spinor `(1, 0)` tensored with itself
  is realized as the field equal to `1` in the `(+, +)` component and `0` in the `(−, +)`
  component.
* Witness: two unit magnetic tori with one flux quantum each (`K₁ = K₂ = 2π`) satisfy every
  hypothesis of `t4_field_zero_modes`; the realized zero-mode fields form a one-dimensional space.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics
open scoped TensorProduct

/-- The constant function `1` on the field-free unit torus. -/
noncomputable def t4ConstOne : torusSmooth 0 1 1 :=
  ⟨fun _ _ => 1, contDiff_const, fun _ _ => rfl, fun _ _ => by simp⟩

/-- The spinor `(1, 0)` on the field-free unit torus. -/
noncomputable def t4UpSpinor : TorusL2 0 1 1 := ((t4ConstOne, 0) : TorusSpinor 0 1 1)

/-- Known answer: `(1, 0) ⊗ (1, 0)` is the field `1` in the `(+, +)` component and `0` in the
`(−, +)` component. -/
example (x₀ x₁ x₂ x₃ : ℝ) :
    t4Field 0 1 1 0 1 1 (t4UpSpinor ⊗ₜ t4UpSpinor) ((0, x₀, x₁), (0, x₂, x₃)) = 1 ∧
      t4Field 0 1 1 0 1 1 (t4UpSpinor ⊗ₜ t4UpSpinor) ((1, x₀, x₁), (0, x₂, x₃)) = 0 := by
  simp only [t4Field, funTensor_tmul]
  constructor
  · show (1 : ℂ) * 1 = 1
    simp
  · show (0 : ℂ) * 1 = 0
    simp

/-- `0 < 1` as a `Fact`, for the unit tori. -/
instance t4FactOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma t4_unit_flux : 2 * Real.pi * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  push_cast; ring

set_option synthInstance.maxHeartbeats 400000 in
/-- Witness: one flux quantum per plane gives a one-dimensional space of realized zero-mode
fields on `ℝ⁴`. -/
example : Module.finrank ℂ ((productZeroModes (l2Dirac (2 * Real.pi) 1 1)
    (l2Dirac (2 * Real.pi) 1 1)).map (t4Field (2 * Real.pi) 1 1 (2 * Real.pi) 1 1)) = 1 :=
  (t4_field_zero_modes (by positivity) (by positivity) 1 1 one_pos one_pos
    t4_unit_flux t4_unit_flux).2

end CoelestisTest.ParticlePhysics
