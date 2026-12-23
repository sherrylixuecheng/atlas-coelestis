import Coelestis.DefectsDiffusion.BoltzmannMatano
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for DD-02 · Boltzmann similarity and Boltzmann–Matano

1. **Known answer, the profile**: `similarityProfile f 4 2 = f 1` (`η = 2/√4 = 1`).
2. **The hypotheses can hold together (constant `D`)**: the classical diffusion-couple profile
   `f(η) = ∫₀^η exp(−ζ²/4) dζ` (`= √π erf(η/2)`) with `D = 1` solves the Boltzmann equation, its
   flux `exp(−η²/4)` vanishes at both ends and `η f′(η)` is integrable on the line. Hence by
   DD-02.1 `c(t, x) = f(x/√t)` solves Fick's second law `∂c/∂t = ∂²c/∂x²` for `t > 0`, and
   DD-02.2–DD-02.4 apply to it.
3. **Known answer, Matano**: for this profile DD-02.2 at `η* = 0` gives
   `∫_{−∞}^0 η exp(−η²/4) dη = −2` (since `D f′(0) = 1`), the textbook Gaussian half-moment,
   and DD-02.4 gives `∫ η exp(−η²/4) dη = 0` (an odd integrand).
4. **The Boltzmann equation is not automatic**: `f(η) = η` with `D = 1` violates it at `η = 2`,
   so by DD-02.1 `c = x/√t` does not solve `∂c/∂t = ∂²c/∂x²`.
5. **A nonlinear known answer**: `f(η) = η` with `D(c) = −c²/4` does solve the Boltzmann equation
   (flux `−η²/4`, derivative `−η/2`); the coefficient is negative, so this is only an algebraic
   check of DD-02.1, not a physical diffusion couple.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion Filter Topology MeasureTheory Set

/-- Test 1. -/
example (f : ℝ → ℝ) : similarityProfile f 4 2 = f 1 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [similarityProfile, h]

/-- The diffusion-couple profile `∫₀^η exp(−ζ²/4) dζ = √π erf(η/2)`. -/
private noncomputable def erfProfile (η : ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..η, Real.exp (-(ζ ^ 2 / 4))

private lemma continuous_gauss : Continuous fun ζ : ℝ => Real.exp (-(ζ ^ 2 / 4)) := by
  fun_prop

private lemma hasDerivAt_erfProfile (η : ℝ) :
    HasDerivAt erfProfile (Real.exp (-(η ^ 2 / 4))) η :=
  (continuous_gauss.integral_hasStrictDerivAt 0 η).hasDerivAt

private lemma deriv_erfProfile : deriv erfProfile = fun η => Real.exp (-(η ^ 2 / 4)) :=
  funext fun η => (hasDerivAt_erfProfile η).deriv

private lemma erf_flux :
    (fun η => (fun _ : ℝ => (1 : ℝ)) (erfProfile η) * deriv erfProfile η) =
      fun η => Real.exp (-(η ^ 2 / 4)) := by
  funext η; simp [deriv_erfProfile]

private lemma erf_differentiable : Differentiable ℝ erfProfile :=
  fun η => (hasDerivAt_erfProfile η).differentiableAt

private lemma erf_flux_differentiable :
    Differentiable ℝ (fun η => (fun _ : ℝ => (1 : ℝ)) (erfProfile η) * deriv erfProfile η) := by
  rw [erf_flux]; fun_prop

private lemma erf_ode (η : ℝ) :
    -(η / 2) * deriv erfProfile η =
      deriv (fun ζ => (fun _ : ℝ => (1 : ℝ)) (erfProfile ζ) * deriv erfProfile ζ) η := by
  rw [erf_flux, deriv_erfProfile]
  have h : HasDerivAt (fun ζ : ℝ => Real.exp (-(ζ ^ 2 / 4)))
      (Real.exp (-(η ^ 2 / 4)) * -(2 * η ^ 1 * 1 / 4)) η :=
    ((((hasDerivAt_id η).pow 2).div_const 4).neg).exp
  rw [h.deriv]
  ring

private lemma tendsto_sq_div_atBot : Tendsto (fun η : ℝ => η ^ 2 / 4) atBot atTop := by
  have h := ((tendsto_pow_atTop (two_ne_zero)).comp tendsto_neg_atBot_atTop).atTop_div_const
    (show (0 : ℝ) < 4 by norm_num)
  simpa [Function.comp_def] using h

private lemma tendsto_sq_div_atTop : Tendsto (fun η : ℝ => η ^ 2 / 4) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)

private lemma erf_flux_atBot :
    Tendsto (fun η => (fun _ : ℝ => (1 : ℝ)) (erfProfile η) * deriv erfProfile η) atBot (𝓝 0) := by
  rw [erf_flux]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sq_div_atBot

private lemma erf_flux_atTop :
    Tendsto (fun η => (fun _ : ℝ => (1 : ℝ)) (erfProfile η) * deriv erfProfile η) atTop (𝓝 0) := by
  rw [erf_flux]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_sq_div_atTop

private lemma erf_moment_integrable : Integrable (fun η => η * deriv erfProfile η) := by
  have h := integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  have e : (fun x : ℝ => x * Real.exp (-(1 / 4) * x ^ 2)) =
      fun η : ℝ => η * Real.exp (-(η ^ 2 / 4)) := by
    funext x; ring_nf
  rw [e] at h
  rw [deriv_erfProfile]
  exact h

/-- Test 2: `c(t, x) = f(x/√t)` with the erf profile solves Fick's second law with `D = 1`. -/
example : ∀ t > 0, ∀ x, deriv (fun s => similarityProfile erfProfile s x) t =
    -deriv (intrinsicFlux (fun y => (fun _ : ℝ => (1 : ℝ)) (similarityProfile erfProfile t y))
      (similarityProfile erfProfile t)) x :=
  (boltzmann_similarity_iff (D := fun _ => 1) erf_differentiable
    erf_flux_differentiable).mpr erf_ode

/-- Test 2 (laboratory Matano formula applies): at `t = 1`, `x* = 0`. -/
example (hint : IntegrableOn (fun x => x * deriv (similarityProfile erfProfile 1) x) (Iic 0)) :
    intrinsicFlux (fun y => (fun _ : ℝ => (1 : ℝ)) (similarityProfile erfProfile 1 y))
        (similarityProfile erfProfile 1) 0 =
      1 / (2 * 1) * ∫ x in Iic 0, x * deriv (similarityProfile erfProfile 1) x :=
  boltzmann_matano (D := fun _ => 1) erf_differentiable erf_flux_differentiable erf_ode
    erf_flux_atBot one_pos 0 hint

/-- Test 3: DD-02.2 at `η* = 0` gives the Gaussian half-moment `∫_{−∞}^0 η e^{−η²/4} dη = −2`. -/
example : ∫ η in Iic (0 : ℝ), η * Real.exp (-(η ^ 2 / 4)) = -2 := by
  have h := matano_flux_eq (D := fun _ => 1) erf_flux_differentiable erf_ode erf_flux_atBot 0
    erf_moment_integrable.integrableOn
  simp only [deriv_erfProfile] at h
  norm_num at h
  linarith

/-- Test 3 (continued): DD-02.4, the origin is the Matano plane. -/
example : ∫ η, η * Real.exp (-(η ^ 2 / 4)) = 0 := by
  have h := matano_plane (D := fun _ => 1) erf_flux_differentiable erf_ode erf_flux_atBot
    erf_flux_atTop
    erf_moment_integrable
  simpa [deriv_erfProfile] using h

/-- Test 4: `f(η) = η` with `D = 1` violates the Boltzmann equation, so `x/√t` does not solve
`∂c/∂t = ∂²c/∂x²`. -/
example : ¬ ∀ t > 0, ∀ x, deriv (fun s => similarityProfile (fun η => η) s x) t =
    -deriv (intrinsicFlux (fun y => (fun _ : ℝ => (1 : ℝ)) (similarityProfile (fun η => η) t y))
      (similarityProfile (fun η => η) t)) x := by
  rw [boltzmann_similarity_iff (D := fun _ => 1) (f := fun η => η) differentiable_id (by simp)]
  intro h
  have h2 := h 2
  simp at h2

/-- Test 5: `f(η) = η` with `D(c) = −c²/4` solves the Boltzmann equation. -/
example : ∀ t > 0, ∀ x, deriv (fun s => similarityProfile (fun η => η) s x) t =
    -deriv (intrinsicFlux
      (fun y => (fun c : ℝ => -(c ^ 2 / 4)) (similarityProfile (fun η => η) t y))
      (similarityProfile (fun η => η) t)) x := by
  rw [boltzmann_similarity_iff (D := fun c => -(c ^ 2 / 4)) (f := fun η => η) differentiable_id
    (by simp)]
  intro η
  have h : HasDerivAt (fun ζ : ℝ => -(ζ ^ 2 / 4)) (-(2 * η / 4)) η := by
    convert ((hasDerivAt_pow 2 η).div_const 4).neg using 1
    ring
  simp only [deriv_id'', mul_one]
  rw [h.deriv]
  ring

end Coelestis.DefectsDiffusion.Test
