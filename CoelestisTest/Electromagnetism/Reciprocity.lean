import Coelestis.Electromagnetism.Reciprocity
import Coelestis.Electromagnetism.SilverMuellerCutoffReciprocity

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
private lemma fderiv_coord (j : Fin 3) (x v : R3) :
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


/-! ### A non-degenerate witness for `lorentz_reciprocity_integral`

Static limit `ω = 0` in the medium `ε = μ = 1`. Configuration 1 is the uniform field `E₁ = e₀`
with `H₁ = J₁ = 0`. Configuration 2 is the localized magnetostatic field `H₂ = ψ e₁`, where `ψ` is
the smooth radial bump `radialCutoff (1/2)` (equal to `1` near the origin and `0` for `‖x‖ ≥ 1`),
with `E₂ = 0` and the current `J₂ = ∇ × H₂`. The reciprocity flux `E₁ × H₂ = ψ e₂` is integrable
with integrable derivative, so the theorem applies; its conclusion
`∫ (E₁ · J₂ − E₂ · J₁) = ∫ (−∂₂ψ) = 0` is a genuine cancellation over space, because the
integrand `−∂₂ψ` is non-zero at some point. -/

/-- The bump `ψ`, complexified. -/
private noncomputable def bumpR (x : R3) : ℂ := ((radialCutoff (1 / 2) x : ℝ) : ℂ)

private lemma contDiff_bumpR : ContDiff ℝ 1 bumpR :=
  Complex.ofRealCLM.contDiff.comp (contDiff_radialCutoff _)

private lemma hasCompactSupport_bumpR : HasCompactSupport bumpR :=
  (hasCompactSupport_radialCutoff (by norm_num : (0 : ℝ) < 1 / 2)).comp_left Complex.ofReal_zero

private lemma bumpR_eq_zero {x : R3} (hx : 1 ≤ ‖x‖) : bumpR x = 0 := by
  have hx2 : 2 * (1 / 2 : ℝ) ≤ ‖x‖ := by linarith
  simp only [bumpR]
  rw [radialCutoff_eq_zero (by norm_num : (0 : ℝ) < 1 / 2) hx2]
  simp

/-- `∂₂ψ`. -/
private noncomputable def dBumpR (x : R3) : ℂ := fderiv ℝ bumpR x (EuclideanSpace.single 2 1)

private lemma exists_dBumpR_ne_zero : ∃ x, dBumpR x ≠ 0 := by
  by_contra hall
  push Not at hall
  let γ : ℝ → R3 := fun t => t • EuclideanSpace.single 2 1
  have hγ : ∀ t, HasDerivAt γ (EuclideanSpace.single 2 1) t := fun t => by
    simpa [γ] using (hasDerivAt_id t).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hd : ∀ t, HasDerivAt (fun t => bumpR (γ t)) 0 t := fun t => by
    have h1 := ((contDiff_bumpR.differentiable one_ne_zero) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have h2 : fderiv ℝ bumpR (γ t) (EuclideanSpace.single 2 1) = 0 := hall (γ t)
    rw [h2] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 0 1
  have h0 : bumpR (γ 0) = 1 := by
    simp only [γ, bumpR, zero_smul]
    rw [radialCutoff_eq_one (by norm_num) (by simp)]
    simp
  have h1 : bumpR (γ 1) = 0 := bumpR_eq_zero (by simp [γ])
  rw [h0, h1] at hconst
  exact one_ne_zero hconst

/-- The magnetostatic field `H₂ = ψ e₁`. -/
private noncomputable def bumpH (x : R3) : Fin 3 → ℂ := bumpR x • ![0, 1, 0]

/-- Known answer: the `e₀` component of `J₂ = ∇ × (ψ e₁)` is `−∂₂ψ`. -/
private lemma phasorCurl_bumpH_zero (x : R3) : phasorCurl bumpH x 0 = -dBumpR x := by
  have h1 : (fun y => bumpH y 1) = bumpR := by funext y; simp [bumpH]
  have h2 : (fun y => bumpH y 2) = fun _ => 0 := by funext y; simp [bumpH]
  simp [phasorCurl, phasorPartial, h1, h2, dBumpR]

/-- Witness and known answer: the reaction integral of the uniform field against the localized
current vanishes, although the reaction density is non-zero somewhere. -/
example :
    ∫ x : R3, ((![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ phasorCurl bumpH x -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ)) = 0 ∧
    ∃ x : R3, (![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ phasorCurl bumpH x -
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) ≠ 0 := by
  have hcurl0 : ∀ (e : Fin 3 → ℂ) (x : R3), phasorCurl (fun _ => e) x = 0 := by
    intro e x; ext i; fin_cases i <;> simp [phasorCurl, phasorPartial]
  have hdot (x : R3) : (![1, 0, 0] : Fin 3 → ℂ) ⬝ᵥ phasorCurl bumpH x = -dBumpR x := by
    rw [← phasorCurl_bumpH_zero x]; simp [dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_⟩
  · have hflux : reciprocityFlux (fun _ => ![1, 0, 0]) (fun _ => 0) (fun _ => 0) bumpH =
        fun x => ![0, 0, bumpR x] := by
      funext x j
      fin_cases j <;> simp [reciprocityFlux, bumpH, cross_apply]
    have hbInt : Integrable bumpR :=
      contDiff_bumpR.continuous.integrable_of_hasCompactSupport hasCompactSupport_bumpR
    have hdInt : Integrable dBumpR :=
      ((contDiff_bumpR.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hasCompactSupport_bumpR.fderiv_apply (𝕜 := ℝ) _)
    refine lorentz_reciprocity_integral 0 (fun _ => 1) (fun _ => 1)
      (fun _ => ![1, 0, 0]) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) bumpH (phasorCurl bumpH)
      (fun _ => transpose_one) (fun _ => transpose_one)
      (differentiable_const _) (differentiable_const _) (differentiable_const _)
      ((contDiff_bumpR.differentiable one_ne_zero).smul_const _) ?_ ?_ ?_ ?_ ?_ ?_
    · intro x; rw [hcurl0]; simp
    · intro x; rw [hcurl0]; simp
    · intro x; rw [hcurl0]; simp
    · intro x; simp
    · intro j; rw [hflux]
      fin_cases j
      · simp
      · simp
      · simpa using hbInt
    · intro j; rw [hflux]
      fin_cases j
      · have h0 : phasorPartial (fun x : R3 => (![0, 0, bumpR x] : Fin 3 → ℂ)) 0 0 = 0 := by
          funext x; simp [phasorPartial]
        simp only [Fin.zero_eta, Fin.isValue] at h0 ⊢
        rw [h0]; exact integrable_zero _ _ _
      · have h1 : phasorPartial (fun x : R3 => (![0, 0, bumpR x] : Fin 3 → ℂ)) 1 1 = 0 := by
          funext x; simp [phasorPartial]
        simp only [Fin.mk_one, Fin.isValue] at h1 ⊢
        rw [h1]; exact integrable_zero _ _ _
      · have h2 : phasorPartial (fun x : R3 => (![0, 0, bumpR x] : Fin 3 → ℂ)) 2 2 = dBumpR := by
          have e2 : (fun y : R3 => (![0, 0, bumpR y] : Fin 3 → ℂ) 2) = bumpR := by funext y; simp
          funext x; simp only [phasorPartial, e2, dBumpR]
        simp only [Fin.reduceFinMk, Fin.isValue] at h2 ⊢
        rw [h2]; exact hdInt
  · obtain ⟨x, hx⟩ := exists_dBumpR_ne_zero
    exact ⟨x, by simpa [hdot] using hx⟩

end Coelestis.Electromagnetism.Test
