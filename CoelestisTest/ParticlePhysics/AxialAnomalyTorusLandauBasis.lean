import Coelestis.ParticlePhysics.AxialAnomalyTorusLandauBasis

/-!
# Tests for the Landau-level basis on the magnetic torus (PP-10)

Witness: `K = 2π`, `Lₓ = L_y = 1`, `N = 1` satisfy the flux quantization `KLₓL_y = 2πN`, so all
hypotheses of the main theorems hold together. The orthonormal and total family then gives a
Hilbert basis of the `L²` completion.

Known answers: the chirality of `(0, e_{3,0})` is `−1`; the block index of `(0, e_{2,0})` is
`(3, 0)`, the same as that of `(e_{3,0}, 0)`; distinct spinors are orthogonal and each has norm
one.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

instance landauBasisUnitPeriod : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

theorem landauBasis_two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- Flux quantization with one flux quantum on the unit torus. -/
theorem landauBasis_unit_flux : 2 * Real.pi * 1 * 1 = 2 * Real.pi * ((1 : ℕ) : ℝ) := by
  push_cast; ring

/-- The unit-torus Landau spinors. -/
noncomputable abbrev unitLandau : Bool × (ℕ × Fin 1) → TorusL2 (2 * Real.pi) 1 1 :=
  torusLandauSpinor landauBasis_two_pi_pos 1 one_pos landauBasis_unit_flux

/-- Witness: the family is orthonormal. -/
example : Orthonormal ℂ unitLandau :=
  torusLandauSpinor_orthonormal _ _ _ _

/-- Witness: the family is total in the completion. -/
example : (Submodule.span ℂ (Set.range fun i =>
    (unitLandau i : UniformSpace.Completion (TorusL2 (2 * Real.pi) 1 1)))).topologicalClosure = ⊤ :=
  torusLandauSpinor_total _ _ _ _

/-- Together they give a Hilbert basis of the `L²` completion of the unit torus. -/
noncomputable def unitLandauBasis :
    HilbertBasis (Bool × (ℕ × Fin 1)) ℂ (UniformSpace.Completion (TorusL2 (2 * Real.pi) 1 1)) :=
  HilbertBasis.mk ((torusLandauSpinor_orthonormal landauBasis_two_pi_pos 1 one_pos
      landauBasis_unit_flux).comp_linearIsometry UniformSpace.Completion.toComplₗᵢ)
    (torusLandauSpinor_total landauBasis_two_pi_pos 1 one_pos landauBasis_unit_flux).ge

/-- Known answer: the chirality of `(0, e_{3,0})` is `−1`. -/
example : l2Chirality (2 * Real.pi) 1 1 (unitLandau (false, (3, 0))) = -unitLandau (false, (3, 0)) := by
  rw [torusLandauSpinor_chirality]
  simp

/-- Known answer: the chirality of `(e_{0,0}, 0)` is `+1`. -/
example : l2Chirality (2 * Real.pi) 1 1 (unitLandau (true, (0, 0))) = unitLandau (true, (0, 0)) := by
  rw [torusLandauSpinor_chirality]
  simp

/-- Known answer: `(0, e_{2,0})` and `(e_{3,0}, 0)` share the block `(3, 0)`. -/
example : torusLandauBlock 1 (false, (2, 0)) = (3, 0) ∧
    torusLandauBlock 1 (true, (3, 0)) = (3, 0) := ⟨rfl, rfl⟩

/-- Known answer: `(e_{1,0}, 0)` is orthogonal to `(0, e_{0,0})`, and `(e_{2,0}, 0)` has norm one. -/
example : inner ℂ (unitLandau (true, (1, 0))) (unitLandau (false, (0, 0))) = 0 ∧
    ‖unitLandau (true, (2, 0))‖ = 1 :=
  ⟨(torusLandauSpinor_orthonormal _ _ _ _).2 (by decide),
    (torusLandauSpinor_orthonormal _ _ _ _).1 _⟩

/-- `D̸(e_{1,0}, 0)` lies in the span of its block. -/
example : l2Dirac (2 * Real.pi) 1 1 (unitLandau (true, (1, 0))) ∈
    Submodule.span ℂ (unitLandau '' (torusLandauBlock 1 ⁻¹' {(1, 0)})) :=
  torusLandauSpinor_dirac_mem _ _ _ _ (true, (1, 0))

end CoelestisTest.ParticlePhysics
