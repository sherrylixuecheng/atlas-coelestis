import Coelestis.ParticlePhysics.AxialAnomalyTorusL2

/-!
# Tests for the `L²` structure on magnetic-torus spinors (PP-10)

* Known answer: with no field (`K = 0`) on the unit torus the constant spinor `(1, 0)` is
  smooth and quasi-periodic, and its squared norm is the cell area `1`.
* Witness: two unit magnetic tori with one flux quantum each (`K₁ = K₂ = 2π`) satisfy every
  hypothesis of `torus_four_dim_all_zero_modes`; `ker D̸₄` is then one-dimensional.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics MeasureTheory

/-- The constant function `1` on the field-free unit torus. -/
noncomputable def constOne : torusSmooth 0 1 1 :=
  ⟨fun _ _ => 1, contDiff_const, fun _ _ => rfl, fun _ _ => by simp⟩

/-- Known answer: `⟪(1, 0), (1, 0)⟫ = area of the cell = 1`. -/
example : spinorInner ((constOne, 0) : TorusSpinor 0 1 1) (constOne, 0) = 1 := by
  rw [spinorInner_self]
  have h : ∀ p : ℝ × ℝ, ‖((constOne, 0) : TorusSpinor 0 1 1).1.1 p.1 p.2‖ ^ 2 +
      ‖((constOne, 0) : TorusSpinor 0 1 1).2.1 p.1 p.2‖ ^ 2 = 1 := fun p => by
    simp [constOne]
  simp only [h, setIntegral_const, smul_eq_mul, mul_one]
  rw [torusCell, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

lemma unit_flux_one : 2 * Real.pi * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  push_cast; ring

set_option synthInstance.maxHeartbeats 400000 in
/-- Witness: one flux quantum per plane gives exactly one four-dimensional zero mode. -/
example : Module.finrank ℂ (LinearMap.ker (dirac4 (l2Dirac (2 * Real.pi) 1 1)
    (l2Chirality (2 * Real.pi) 1 1) (l2Dirac (2 * Real.pi) 1 1))) = 1 :=
  (torus_four_dim_all_zero_modes (by positivity) (by positivity) 1 1 one_pos one_pos
    unit_flux_one unit_flux_one).2.1

/-- Witness: on the unit torus with `K = 2π`, `ker D̸² = ker D̸`. -/
example : LinearMap.ker (l2Dirac (2 * Real.pi) 1 1 * l2Dirac (2 * Real.pi) 1 1) =
    LinearMap.ker (l2Dirac (2 * Real.pi) 1 1) :=
  l2Dirac_ker_sq

end CoelestisTest.ParticlePhysics
