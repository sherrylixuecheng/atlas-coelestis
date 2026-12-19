import Coelestis.Electromagnetism.Reciprocity

/-!
# Tests for EL-22 · Lorentz reciprocity and Babinet's principle

1. **The hypotheses can hold together** (the statements are not vacuous):
   - a uniform phasor field `E = e`, `H = 0` in the medium `ε = 1`, `μ = 1` with source
     `J = iω e` satisfies both time-harmonic Maxwell equations everywhere; for two such
     configurations the reaction difference cancels pointwise and the reciprocity flux is zero,
     so `lorentz_reciprocity_integral` applies. This tests only the difference integral, not the
     separate convergence of the two overlap integrals;
   - Babinet: an integrable incident datum (indicator of a unit disc), a half-plane aperture
     `{r | r 0 ≤ 0}` and an observation point at height `z = 1` meet every hypothesis of
     `babinet_principle_of_integrable`.
2. **Known answers**:
   - the divergence of the position field `x ↦ x` is `3`;
   - the curl of a constant field is zero;
   - the Green function at the foot point `x = r` is `e^{ikz}/z`;
   - an empty aperture transmits nothing, and the fully open screen gives the unobstructed field.
-/

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism MeasureTheory Matrix

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- Derivative of a Cartesian coordinate, cast to `ℂ`. -/
lemma fderiv_coord (j : Fin 3) (x v : R3) :
    fderiv ℝ (fun y : R3 => ((y j : ℝ) : ℂ)) x v = ((v j : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y : R3 => ((y j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) x :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Known answer: `∇ · x = 3`. -/
example (x : R3) : phasorDiv (fun y j => ((y j : ℝ) : ℂ)) x = 3 := by
  simp only [phasorDiv, phasorPartial, fderiv_coord]
  simp
  norm_num

/-- Known answer: the curl of a constant field vanishes. -/
example (e : Fin 3 → ℂ) (x : R3) : phasorCurl (fun _ => e) x = 0 := by
  ext i
  fin_cases i <;> simp [phasorCurl, phasorPartial]

/-- Test 1a: a uniform field `E = e`, `H = 0` with `J = iω e` in the medium `ε = μ = 1` satisfies
the time-harmonic Maxwell equations, and the reciprocity integral applies to two such fields. -/
example (ω : ℝ) (e₁ e₂ : Fin 3 → ℂ) :
    ∫ _x : R3, (e₁ ⬝ᵥ ((Complex.I * ω) • e₂) - e₂ ⬝ᵥ ((Complex.I * ω) • e₁)) = 0 := by
  have hcurl : ∀ (e : Fin 3 → ℂ) (x : R3), phasorCurl (fun _ => e) x = 0 := by
    intro e x; ext i; fin_cases i <;> simp [phasorCurl, phasorPartial]
  have hflux : reciprocityFlux (fun _ : R3 => e₁) (fun _ => 0) (fun _ => e₂) (fun _ => 0) =
      fun _ => 0 := by
    funext x; simp [reciprocityFlux]
  refine lorentz_reciprocity_integral ω (fun _ => 1) (fun _ => 1)
    (fun _ => e₁) (fun _ => 0) (fun _ => (Complex.I * ω) • e₁)
    (fun _ => e₂) (fun _ => 0) (fun _ => (Complex.I * ω) • e₂)
    (fun _ => transpose_one) (fun _ => transpose_one)
    (differentiable_const _) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; rw [hcurl]; simp
  · intro x; rw [hcurl]; simp
  · intro x; rw [hcurl]; simp
  · intro x; rw [hcurl]; simp
  · intro j; rw [hflux]; exact integrable_zero _ _ _
  · intro j; rw [hflux]; unfold phasorPartial; simp

/-- Known answer: at the foot point `x = r` the distance is `z` and `G = e^{ikz}/z`. -/
example (k : ℝ) {z : ℝ} (hz : 0 < z) (x : ScreenPlane) :
    kirchhoffGreen k z x x = Complex.exp (((k * z : ℝ) : ℂ) * Complex.I) / (z : ℂ) := by
  have hs : screenDist z x x = z := by
    simp [screenDist, Real.sqrt_sq hz.le]
  simp [kirchhoffGreen, hs]

/-- Known answer: an empty aperture transmits nothing. -/
example (k z : ℝ) (U dU : ScreenPlane → ℂ) (x : ScreenPlane) :
    kirchhoffField k z ∅ U dU x = 0 := by
  simp [kirchhoffField]

/-- Test 1b: a disc-limited incident datum, a half-plane aperture and `z = 1` satisfy the
hypotheses of Babinet's principle. -/
example (k : ℝ) (x : ScreenPlane) :
    let A : Set ScreenPlane := {r | r 0 ≤ 0}
    let U : ScreenPlane → ℂ := (Metric.ball (0 : ScreenPlane) 1).indicator (fun _ => 1)
    kirchhoffField k 1 A U U x + kirchhoffField k 1 Aᶜ U U x =
      kirchhoffField k 1 Set.univ U U x := by
  intro A U
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hU : Integrable U :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const (measure_ball_lt_top).ne)
  exact babinet_principle_of_integrable k one_pos A hA U U hU hU x

/-- The unobstructed field is the integral over the whole plane: the fully open screen with
`Aᶜ = ∅` reproduces it. -/
example (k z : ℝ) (U dU : ScreenPlane → ℂ) (x : ScreenPlane)
    (hIntegrable : Integrable (kirchhoffIntegrand k z U dU x)) :
    kirchhoffField k z Set.univ U dU x + kirchhoffField k z (Set.univ)ᶜ U dU x =
      kirchhoffField k z Set.univ U dU x :=
  babinet_principle k z Set.univ MeasurableSet.univ U dU x hIntegrable

end Coelestis.Electromagnetism.Test
