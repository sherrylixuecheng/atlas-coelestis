import Coelestis.Electromagnetism.SkinDepth

/-!
# Tests for EL-26 · Skin depth in a good conductor

1. **The hypotheses can hold together** (the statements are not vacuous): `μ = 1`, `σ = 2`, `ω = 1`
   are positive, and the penetrating wave itself satisfies every hypothesis of the uniqueness
   theorem EL-26.6 (it solves the diffusion equation on `z > 0` and is bounded there).
2. **Known answers**:
   - `μσω = 2` gives skin depth `δ = 1`, wavenumber `k = 1 + i` and `k² = 2i`;
   - the field at the surface is `E₀`, and at depth `δ` its modulus is `|E₀|/e`;
   - the surface impedance for `σ = 2`, `δ = 1` is `(1 − i)/2`;
   - with no displacement current (`ε = 0`) the exact wavenumber is the quasi-static `(1 + i)/δ`.
-/

namespace Coelestis.Electromagnetism.SkinDepthTest

open Coelestis.Electromagnetism Complex

private lemma pos_witness : (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 := ⟨one_pos, two_pos⟩

/-- `δ = √(2/(1·2·1)) = 1`. -/
private lemma skinDepth_example : skinDepth 1 2 1 = 1 := by
  norm_num [skinDepth]

private lemma skinWavenumber_example : skinWavenumber 1 = 1 + I := by
  simp [skinWavenumber]

private lemma skinWavenumber_sq_example : skinWavenumber (skinDepth 1 2 1) ^ 2 = 2 * I := by
  rw [(skinWavenumber_sq one_pos two_pos one_pos).2]
  push_cast; ring

private lemma skinField_surface (E₀ : ℂ) : skinField E₀ 1 0 = E₀ := by
  simp [skinField]

private lemma skinField_one_depth (E₀ : ℂ) : ‖skinField E₀ 1 1‖ = ‖E₀‖ * Real.exp (-1) := by
  rw [norm_skinField]; norm_num

private lemma surfaceImpedance_example : surfaceImpedance 2 1 = (1 - I) / 2 := by
  simp [surfaceImpedance]

private lemma exactWavenumber_no_displacement :
    exactWavenumber 1 0 2 1 = skinWavenumber (skinDepth 1 2 1) := by
  simp [exactWavenumber]

/-- The penetrating wave satisfies the hypotheses of EL-26.6 (non-vacuity), and the theorem
returns it. -/
private lemma bounded_witness :
    ∃ E₀ : ℂ, ∀ z, 0 < z → skinField 1 (skinDepth 1 2 1) z = skinField E₀ (skinDepth 1 2 1) z := by
  refine bounded_solution_eq_skinField (μ := 1) (σ := 2) (ω := 1) one_pos two_pos one_pos
    (f' := fun y => I * skinWavenumber (skinDepth 1 2 1) * skinField 1 (skinDepth 1 2 1) y)
    (fun z _ => (skinField_solves one_pos two_pos one_pos 1 z).1)
    (fun z _ => (skinField_solves one_pos two_pos one_pos 1 z).2) ⟨1, fun z hz => ?_⟩
  rw [norm_skinField, norm_one, one_mul, skinDepth_example]
  exact Real.exp_le_one_iff.2 (by linarith)

end Coelestis.Electromagnetism.SkinDepthTest
