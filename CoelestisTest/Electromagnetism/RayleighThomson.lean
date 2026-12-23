import Coelestis.Electromagnetism.RayleighThomson

/-!
# Tests for EL-20 · Rayleigh scattering (λ⁻⁴ law) and the Thomson cross section

1. **The hypotheses can hold together** (the statements are not vacuous): `ε₀ = c = r = ω = 1` are
   positive, the coordinate vector `e₀` is a unit direction and a nonzero amplitude, and the
   coordinate vectors `(e₀, e₁, e₂)` form the orthonormal frame required for unpolarized light.
2. **Known answers**:
   - from the definitions, the incident field at `t = 0` is `E₀`, and a real polarizability `a`
     induces `p(0) = a E₀`;
   - a unit scatterer (`α = 1`, `|E₀| = 1`, `ε₀ = c = ω = 1`) radiates on average `1/(12π)`;
   - halving the wavelength multiplies the Rayleigh power by `2⁴ = 16`;
   - no Thomson scattering along the polarization direction;
   - the classical electron radius for `e = m = ε₀ = c = 1` is `1/(4π)`, so `σ_T = 1/(6π)`, and
     the Thomson cross section is the same at `ω = 1` and `ω = 2`;
   - unpolarized Thomson scattering: forward (`θ = 0`) gives `r_e²`, at `θ = 90°` it gives `r_e²/2`.
-/

namespace Coelestis.Electromagnetism.RayleighThomsonTest

open Coelestis.Electromagnetism Real
open scoped InnerProductSpace

/-- The unit coordinate vectors of Euclidean 3-space. -/
private noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

private lemma e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h
  have := norm_e i
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The coordinate frame is orthonormal. -/
private lemma frame_orthonormal : Orthonormal ℝ ![e 0, e 1, e 2] := by
  have h : ![e 0, e 1, e 2] = fun i => EuclideanSpace.single i (1 : ℝ) := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact EuclideanSpace.orthonormal_single

/-- Test 1: the hypotheses of the theorems hold together. -/
example : (0 : ℝ) < 1 ∧ ‖e 0‖ = 1 ∧ e 0 ≠ 0 ∧ Orthonormal ℝ ![e 0, e 1, e 2] :=
  ⟨one_pos, norm_e 0, e_ne_zero 0, frame_orthonormal⟩

/-- Test 2a: the incident field at `t = 0` is the amplitude. -/
example (E₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) : incidentField E₀ ω 0 = E₀ := by
  simp [incidentField]

/-- Test 2b: a real polarizability `a` induces `p(0) = a E₀`. -/
example (a : ℝ) (E₀ : EuclideanSpace ℝ (Fin 3)) (ω : ℝ) :
    inducedDipole (a : ℂ) E₀ ω 0 = a • E₀ := by
  simp [inducedDipole]

/-- Test 2c: a unit scatterer radiates on average `1/(12π)`. -/
example : scatteredAveragePower 1 1 1 1 (e 0) 1 = 1 / (12 * π) := by
  rw [scatteredAveragePower_eq one_pos one_pos one_pos 1 (e 0) one_pos, norm_e, norm_one]
  ring

/-- Test 2d: the λ⁻⁴ law — halving the wavelength multiplies the scattered power by 16. -/
example (α : ℂ) (E₀ : EuclideanSpace ℝ (Fin 3)) {wl : ℝ} (hwl : 0 < wl) :
    scatteredAveragePower 1 1 1 α E₀ (2 * π * 1 / (wl / 2)) =
      16 * scatteredAveragePower 1 1 1 α E₀ (2 * π * 1 / wl) := by
  rw [scatteredAveragePower_wavelength one_pos one_pos one_pos α E₀ (by positivity),
    scatteredAveragePower_wavelength one_pos one_pos one_pos α E₀ hwl]
  field_simp
  ring

/-- Test 2e: no Thomson scattering along the polarization direction. -/
example (e' m ω : ℝ) (hm : m ≠ 0) (hω : 0 < ω) :
    differentialCrossSection 1 1 1 (e 0) (freeElectronPolarizability e' m ω) (e 0) ω = 0 := by
  rw [thomson_differentialCrossSection one_pos one_pos one_pos hm (norm_e 0) (e_ne_zero 0) hω,
    InnerProductGeometry.angle_self (e_ne_zero 0), Real.sin_zero]
  ring

/-- Test 2f: `r_e = 1/(4π)` and `σ_T = 1/(6π)` for `e = m = ε₀ = c = 1`. -/
example : classicalElectronRadius 1 1 1 1 = 1 / (4 * π) ∧
    scatteringCrossSection 1 1 1 (freeElectronPolarizability 1 1 1) (e 0) 1 = 1 / (6 * π) := by
  refine ⟨by rw [classicalElectronRadius]; ring, ?_⟩
  rw [thomson_crossSection one_pos one_pos one_pos one_ne_zero (e_ne_zero 0) one_pos,
    classicalElectronRadius]
  have := pi_pos
  field_simp
  ring

/-- Test 2g: the Thomson cross section does not depend on the frequency. -/
example : scatteringCrossSection 1 1 1 (freeElectronPolarizability 1 1 1) (e 0) 1 =
    scatteringCrossSection 1 1 1 (freeElectronPolarizability 1 1 2) (e 0) 2 := by
  rw [thomson_crossSection one_pos one_pos one_pos one_ne_zero (e_ne_zero 0) one_pos,
    thomson_crossSection one_pos one_pos one_pos one_ne_zero (e_ne_zero 0) two_pos]

/-- Test 2h: unpolarized Thomson scattering is `r_e²` forward and `r_e²/2` at 90°. -/
example (e' m : ℝ) (hm : m ≠ 0) :
    (differentialCrossSection 1 1 1 (e 2) (freeElectronPolarizability e' m 1) ((1 : ℝ) • e 0) 1 +
        differentialCrossSection 1 1 1 (e 2) (freeElectronPolarizability e' m 1)
          ((1 : ℝ) • e 1) 1) / 2 = classicalElectronRadius e' m 1 1 ^ 2 ∧
    (differentialCrossSection 1 1 1 (e 0) (freeElectronPolarizability e' m 1) ((1 : ℝ) • e 0) 1 +
        differentialCrossSection 1 1 1 (e 0) (freeElectronPolarizability e' m 1)
          ((1 : ℝ) • e 1) 1) / 2 = classicalElectronRadius e' m 1 1 ^ 2 / 2 := by
  constructor
  · rw [thomson_unpolarized one_pos one_pos one_pos hm frame_orthonormal (norm_e 2) one_ne_zero
      one_pos, InnerProductGeometry.angle_self (e_ne_zero 2), Real.cos_zero]
    ring
  · rw [thomson_unpolarized one_pos one_pos one_pos hm frame_orthonormal (norm_e 0) one_ne_zero
      one_pos, InnerProductGeometry.cos_angle, norm_e, norm_e]
    simp [e, EuclideanSpace.inner_single_left]
    ring

end Coelestis.Electromagnetism.RayleighThomsonTest
