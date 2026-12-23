import Coelestis.DefectsDiffusion.DiffusionSolutions
import Coelestis.Nonequilibrium.BrownianMotion

/-!
# Tests for DD-06 · Thin-film Gaussian and diffusion-couple error-function solutions

1. **The hypotheses can hold together**: `D = 1`, `t = 1` satisfy `D > 0`, `t > 0`, and every
   theorem applies there (and at `x = ±1` for the initial-step limits).
2. **Known answer**: `erf 0 = 0`, so the diffusion couple sits at the mean concentration at the
   original interface: `c(t, 0) = (c₁ + c₂)/2`; for `c₁ = 1`, `c₂ = 3` this is `2`.
3. **Known answer**: the thin-film surface concentration is `M/√(π D t)`; with `M = 2`,
   `D = 1/π`, `t = 1` it is `2`. A film of amount `5` keeps amount `5` in the half-space.
4. **Cross-check with NE-02**: the thin-film profile is twice the whole-line point-source kernel
   `heatKernel` (the image-source factor `2`).
-/

namespace Coelestis.DefectsDiffusion.Test

open Real Set Filter Topology

/-- Test 1: the hypotheses hold together, and every theorem applies at `D = 1`, `t = 1`. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 := ⟨one_pos, one_pos⟩

example (M x : ℝ) :
    HasDerivAt (fun s => thinFilmProfile M 1 s x) (1 * deriv (deriv (thinFilmProfile M 1 1)) x) 1 :=
  (thinFilm_diffusion_equation one_pos one_pos x).2

example (M : ℝ) : HasDerivAt (thinFilmProfile M 1 1) 0 0 := thinFilm_surface_noFlux one_pos one_pos

example (c₁ c₂ : ℝ) : Tendsto (diffusionCoupleProfile c₁ c₂ 1 1) atBot (𝓝 c₁) ∧
    Tendsto (diffusionCoupleProfile c₁ c₂ 1 1) atTop (𝓝 c₂) ∧
    Tendsto (fun t => diffusionCoupleProfile c₁ c₂ 1 t (-1)) (𝓝[>] 0) (𝓝 c₁) ∧
    Tendsto (fun t => diffusionCoupleProfile c₁ c₂ 1 t 1) (𝓝[>] 0) (𝓝 c₂) :=
  ⟨diffusionCouple_tendsto_atBot one_pos one_pos, diffusionCouple_tendsto_atTop one_pos one_pos,
    diffusionCouple_tendsto_initial_neg one_pos (by norm_num),
    diffusionCouple_tendsto_initial_pos one_pos one_pos⟩

/-- Test 2: `erf 0 = 0`. -/
private theorem erf_zero : erf 0 = 0 := by simp [erf]

/-- Test 2: the couple sits at the mean concentration at the interface. -/
example (c₁ c₂ D t : ℝ) : diffusionCoupleProfile c₁ c₂ D t 0 = (c₁ + c₂) / 2 := by
  simp [diffusionCoupleProfile, erf_zero]

example : diffusionCoupleProfile 1 3 1 1 0 = 2 := by
  simp [diffusionCoupleProfile, erf_zero]; norm_num

/-- Test 3: surface concentration of a film with `M = 2`, `D = 1/π`, `t = 1`. -/
example : thinFilmProfile 2 (1 / π) 1 0 = 2 := by
  have hπ : π ≠ 0 := pi_ne_zero
  simp [thinFilmProfile, hπ]

/-- Test 3: a film of amount `5` keeps amount `5` in the half-space. -/
example : ∫ x in Ioi (0 : ℝ), thinFilmProfile 5 1 1 x = 5 := thinFilm_integral_Ioi one_pos one_pos

/-- Test 4: the thin-film profile is twice NE-02's point-source kernel. -/
example (M D t x : ℝ) (hD : 0 < D) (ht : 0 < t) :
    thinFilmProfile M D t x = 2 * M * Coelestis.Nonequilibrium.heatKernel D t x := by
  have h4 : √(4 * π * D * t) = 2 * √(π * D * t) := by
    rw [show 4 * π * D * t = 2 ^ 2 * (π * D * t) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 0 < √(π * D * t) := Real.sqrt_pos.mpr (by positivity)
  simp only [thinFilmProfile, Coelestis.Nonequilibrium.heatKernel, h4]
  field_simp

end Coelestis.DefectsDiffusion.Test
