import Coelestis.SolidState.DebyeWallerFactor

/-! Tests for `Coelestis.SolidState.DebyeWallerFactor`. -/

set_option autoImplicit false

namespace CoelestisTest.SolidState

open MeasureTheory ProbabilityTheory Complex Coelestis.SolidState

/-- A one-dimensional displacement `u = ω` distributed as `N(0, v)`, probed by `q = 1`. -/
private lemma proj_eq (ω : ℝ) : (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => ω) = ω := by
  simp [dotProduct]

/-- Non-vacuity and known answer: for `u ~ N(0, v)` and `q = 1` all hypotheses hold and the
mean phase factor is `exp(−v/2)`. -/
example (v : NNReal) :
    ∫ ω, cexp (I * ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => ω) : ℝ)) ∂(gaussianReal 0 v) =
      (Real.exp (-(v : ℝ) / 2) : ℂ) := by
  have hG : HasGaussianLaw (fun ω : ℝ => (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => ω))
      (gaussianReal 0 v) := by
    simp_rw [proj_eq]
    exact IsGaussian.hasGaussianLaw_id
  have hC : ∫ ω, (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => ω) ∂(gaussianReal 0 v) = 0 := by
    simp_rw [proj_eq]
    exact integral_id_gaussianReal
  rw [debyeWaller_meanPhase (gaussianReal 0 v) (fun ω _ => ω) _ hG hC]
  have hSq : ∫ ω, ((fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ (fun _ => ω)) ^ 2 ∂(gaussianReal 0 v) = v := by
    simp_rw [proj_eq]
    have hVar := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hVar
    simpa [integral_id_gaussianReal] using hVar
  rw [hSq]

/-- Known answer of the isotropic formula: for `q = (1, 0, 0)` the projected mean square is
one third of the total. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (u : Ω → Fin 3 → ℝ) (s : ℝ)
    (hInt : ∀ i j, Integrable (fun ω => u ω i * u ω j) P)
    (hIso : ∀ i j, ∫ ω, u ω i * u ω j ∂P = if i = j then s / 3 else 0) :
    ∫ ω, (![1, 0, 0] ⬝ᵥ u ω) ^ 2 ∂P = s / 3 := by
  rw [isotropic_meanSq_proj P u _ s hInt (by simpa using hIso)]
  simp [dotProduct, Fin.sum_univ_three]

end CoelestisTest.SolidState
