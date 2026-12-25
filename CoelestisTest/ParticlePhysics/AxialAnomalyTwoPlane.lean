import Coelestis.ParticlePhysics.AxialAnomalyTwoPlane

/-!
# Tests for the two-plane reduction of the four-dimensional index (PP-10)

Abstract witness: `V₁ = V₂ = ℂ`, `D̸ = 0`, `γ⁵ = 1` satisfy the hypotheses, and the product
zero modes are one-dimensional with chirality `+`. Concrete witness: two unit magnetic tori with
one flux quantum each (`K₁ = K₂ = 2π`) give one product zero mode, and the anomaly integral
`(1/32π²)(8K₁K₂)` is `1`.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

/-- Abstract witness: `D̸ = 0`, `γ⁵ = 1` on `ℂ`; `D̸₄² = 0` and one product zero mode. -/
example : dirac4 (0 : Module.End ℂ ℂ) 1 (0 : Module.End ℂ ℂ) *
      dirac4 (0 : Module.End ℂ ℂ) 1 (0 : Module.End ℂ ℂ) =
      TensorProduct.map (0 * 0) 1 + TensorProduct.map 1 ((0 : Module.End ℂ ℂ) * 0) ∧
    Module.finrank ℂ (productZeroModes (0 : Module.End ℂ ℂ) (0 : Module.End ℂ ℂ)) = 1 := by
  refine ⟨dirac4_sq _ _ _ (by simp) (by simp), ?_⟩
  obtain ⟨-, h, -⟩ := productZeroModes_spec (0 : Module.End ℂ ℂ) 1 (0 : Module.End ℂ ℂ) 1
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [h, LinearMap.ker_zero, finrank_top, Module.finrank_self]

lemma unit_flux_two : 2 * Real.pi * 1 * 1 = 2 * Real.pi * (1 : ℕ) := by
  push_cast; ring

set_option synthInstance.maxHeartbeats 400000 in
/-- Concrete witness: one flux quantum in each plane gives one product zero mode. -/
example : Module.finrank ℂ (productZeroModes (smoothDirac (2 * Real.pi) 1 1)
    (smoothDirac (2 * Real.pi) 1 1)) = 1 :=
  (torus_four_dim_zero_modes (by positivity) (by positivity) one_pos one_pos 1 1 one_pos one_pos
    unit_flux_two unit_flux_two).2.2.1

/-- Known answer: the anomaly integral for `K₁ = K₂ = 2π` on unit tori is `1`. -/
example : 1 / (32 * Real.pi ^ 2) * (8 * (2 * Real.pi) * (2 * Real.pi)) * (1 * 1 * 1 * 1) = 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end CoelestisTest.ParticlePhysics
