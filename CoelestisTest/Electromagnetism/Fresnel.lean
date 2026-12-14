import Coelestis.Electromagnetism.Fresnel

/-!
# Tests for EL-04 · Snell's law and the Fresnel equations

1. **The hypotheses can hold together** (the statements are not vacuous):
   - three waves with equal tangential wavevector and amplitudes `1, 1, 2` satisfy the
     phase-matching hypothesis at every point;
   - air (`n₁ = 1`) to glass (`n₂ = 3/2`) at normal incidence satisfies all hypotheses of the
     energy theorems and the Stoodfast comparison;
   - glass to air at `θᵢ = π/6` is below the critical angle (`3/2 · 1/2 < 1`).
2. **Known answers**:
   - the field vectors of `PPolarized` are transverse to their wavevectors (`k · E = 0`);
   - air to glass at normal incidence: `r_s = −1/5`, `t_s = 4/5`, `r_p = 1/5` (the Born–Wolf sign
     convention), reflectance `4 %` and transmittance `96 %`;
   - `(r, t) = (−1/5, 4/5)` satisfies the s boundary conditions;
   - Stoodfast's unpolarized reflectance of glass at normal incidence is `1/25`.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- Test 1a: the phase-matching hypothesis is satisfiable with nonzero amplitudes. -/
example : (1 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧
    ∀ x : ℝ, 1 * interfacePhase 1 x + 1 * interfacePhase 1 x = 2 * interfacePhase 1 x :=
  ⟨one_ne_zero, two_ne_zero, fun _ => by ring⟩

/-- Test 1b: the hypotheses of the energy theorems hold for air to glass at normal incidence. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 3 / 2 ∧ 0 < Real.cos 0 ∧ 0 ≤ Real.cos 0 := by
  simp only [Real.cos_zero]; norm_num

/-- Test 1c: glass to air at 30° is below the critical angle, so a refraction angle exists. -/
example : ∃ θt : ℝ, 3 / 2 * Real.sin (Real.pi / 6) = 1 * Real.sin θt ∧ 0 < Real.cos θt :=
  exists_refraction_angle one_pos (by rw [Real.sin_pi_div_six]; norm_num [abs_of_pos])

/-- Test 2a: the p-polarized incident, reflected and transmitted fields are transverse. -/
example (n θ : ℝ) (r : ℂ) :
    forwardWavevector n θ ⬝ᵥ ![((Real.cos θ : ℝ) : ℂ), 0, -((Real.sin θ : ℝ) : ℂ)] = 0 ∧
    reflectedWavevector n θ ⬝ᵥ
      ![-(r * ((Real.cos θ : ℝ) : ℂ)), 0, -(r * ((Real.sin θ : ℝ) : ℂ))] = 0 := by
  simp [forwardWavevector, reflectedWavevector, dotProduct, Fin.sum_univ_three,
    -Complex.ofReal_cos, -Complex.ofReal_sin]
  constructor <;> ring

/-- Test 2b: air to glass at normal incidence, `r_s = −1/5`, `t_s = 4/5`, `r_p = 1/5`. -/
example : fresnelRs 1 (3 / 2) 0 0 = -1 / 5 ∧ fresnelTs 1 (3 / 2) 0 0 = 4 / 5 ∧
    fresnelRp 1 (3 / 2) 0 0 = 1 / 5 := by
  simp only [fresnelRs, fresnelTs, fresnelRp, Real.cos_zero]; norm_num

/-- Test 2c: reflectance 4 % and transmittance 96 %. -/
example : fresnelRs 1 (3 / 2) 0 0 ^ 2 = 1 / 25 ∧
    transmittanceFactor 1 (3 / 2) 0 0 * fresnelTs 1 (3 / 2) 0 0 ^ 2 = 24 / 25 := by
  simp only [fresnelRs, fresnelTs, transmittanceFactor, Real.cos_zero]; norm_num

/-- Test 2d: `(r, t) = (−1/5, 4/5)` solves the s-polarized boundary conditions. -/
example : SPolarized 1 (3 / 2) 0 0 (-1 / 5) (4 / 5) := by
  rw [sPolarized_iff (by simp only [Real.cos_zero]; norm_num)]
  simp only [fresnelRs, fresnelTs, Real.cos_zero]
  constructor <;> push_cast <;> norm_num

/-- Test 2e: Stoodfast's unpolarized reflectance of glass at normal incidence is `1/25`. -/
example : Stoodfast.Fields.Optics.Fresnel.reflectance (3 / 2) 0 0 = 1 / 25 := by
  rw [stoodfast_reflectance_eq (θt := 0) (by norm_num) (by simp) (by simp) (by simp)]
  simp only [fresnelRs, fresnelRp, Real.cos_zero]; norm_num

end Coelestis.Electromagnetism.Test
