import Coelestis.ParticlePhysics.AxialAnomalyFourDimKernel

/-!
# Tests for the four-dimensional zero-mode theorem (PP-10)

Witness: `V₁ = V₂ = ℂ` with `D̸ = 0` and `γ⁵ = 1` satisfy every hypothesis (symmetric maps,
`γ⁵² = 1`, anticommutation). Known answers: there `ker D̸₄` is one-dimensional, and a tensor
killed by `D̸₁ ⊗ 1` and `1 ⊗ D̸₂` with `D̸ᵢ = 1` must be zero.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics
open scoped TensorProduct

/-- Witness and known answer: `D̸ = 0`, `γ⁵ = 1` on `ℂ` give exactly one zero mode of `D̸₄`,
of chirality `+`. -/
example : Module.finrank ℂ (LinearMap.ker (dirac4 (0 : Module.End ℂ ℂ) 1 (0 : Module.End ℂ ℂ))) = 1 ∧
    ∀ w ∈ LinearMap.ker (dirac4 (0 : Module.End ℂ ℂ) 1 (0 : Module.End ℂ ℂ)),
      chirality4 (1 : Module.End ℂ ℂ) (1 : Module.End ℂ ℂ) w = w := by
  obtain ⟨h, hchi⟩ := dirac4_ker_spec (D₁ := (0 : Module.End ℂ ℂ)) (Γ₁ := 1)
    (D₂ := (0 : Module.End ℂ ℂ)) (Γ₂ := 1) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => by simp) (by simp) (by simp) (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨?_, hchi⟩
  rw [h, LinearMap.ker_zero, finrank_top, Module.finrank_self]

/-- Known answer for the linear-algebra step: with `D̸₁ = D̸₂ = 1` (no zero modes) only the zero
tensor satisfies both equations. -/
example (ψ : ℂ ⊗[ℂ] ℂ) (h1 : TensorProduct.map (1 : Module.End ℂ ℂ) (1 : Module.End ℂ ℂ) ψ = 0) :
    ψ ∈ productZeroModes (1 : Module.End ℂ ℂ) (1 : Module.End ℂ ℂ) ∧ ψ = 0 := by
  refine ⟨mem_productZeroModes_of 1 1 ψ h1 h1, ?_⟩
  simpa [TensorProduct.map_one] using h1

end CoelestisTest.ParticlePhysics
