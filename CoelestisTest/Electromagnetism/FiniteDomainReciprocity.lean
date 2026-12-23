import Coelestis.Electromagnetism.FiniteDomainReciprocity

/-!
# Tests for EL-76 · Lorentz reciprocity on a finite box

1. **The hypotheses hold together with nonzero fields**: at `ω = 0` with `ε = μ = 1`, the
   constant fields `E₁ = x̂`, `H₁ = ŷ`, `E₂ = ŷ`, `H₂ = x̂` and zero currents satisfy every
   hypothesis, on any box `a ≤ b`, with the face trace taken as its defining sum.
2. **Known answer** for the reciprocity flux: `x̂ × ŷ − 0 × 0 = ẑ`.
-/

set_option autoImplicit false

open MeasureTheory Matrix Set

namespace Coelestis.Electromagnetism

local notation "R3" => EuclideanSpace ℝ (Fin 3)

private def ex : Fin 3 → ℂ := ![1, 0, 0]
private def ey : Fin 3 → ℂ := ![0, 1, 0]

private theorem curl_const (A : Fin 3 → ℂ) (x : R3) : phasorCurl (fun _ => A) x = 0 := by
  ext j
  fin_cases j <;> simp [phasorCurl, phasorPartial]

-- Test 1: nonzero constant fields satisfy all hypotheses of the theorem.
example (a b : R3) (hab : a ≤ b) : ∃ T : ℂ,
    (∫ _x in Icc a b, ey ⬝ᵥ (0 : Fin 3 → ℂ) - ex ⬝ᵥ (0 : Fin 3 → ℂ)) = T :=
  ⟨_, lorentz_reciprocity_finite_domain 0 (fun _ => 1) (fun _ => 1)
    (fun _ => ex) (fun _ => ey) (fun _ => 0) (fun _ => ey) (fun _ => ex) (fun _ => 0) a b hab
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (differentiable_const _)
    (by intro x; simp [curl_const]) (by intro x; simp [curl_const])
    (by intro x; simp [curl_const]) (by intro x; simp [curl_const])
    (by simp) _ rfl⟩

-- Test 2: known answer for the flux density.
example : reciprocityFlux (fun _ => ex) (fun _ => 0) (fun _ => 0) (fun _ => ey) (0 : R3) =
    ![0, 0, 1] := by
  ext j
  fin_cases j <;> simp [reciprocityFlux, ex, ey, cross_apply]


/-! ### Test 3: a non-degenerate witness with a non-zero reaction and a non-zero face trace

Static limit `ω = 0`, `ε = μ = 1` on the unit box `[0, 1]³`: `E₁ = x̂`, `H₁ = J₁ = 0`, and the
magnetostatic field `H₂ = x₂ ŷ` with `E₂ = 0` and current `J₂ = ∇ × H₂ = −x̂`. The reaction density
`E₂ · J₁ − E₁ · J₂ = 1` is non-zero, and the face trace of the flux `E₁ × H₂ = x₂ ẑ` is `1` (the top
face `x₂ = 1`). Supplying `boundaryTrace = 1` with its face computation, the theorem gives the known
answer `1` for the reaction integral. -/

private lemma fderiv_coordC (j : Fin 3) (x v : R3) :
    fderiv ℝ (fun y : R3 => ((y j : ℝ) : ℂ)) x v = ((v j : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y : R3 => ((y j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)) x :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The magnetostatic field `H₂ = x₂ ŷ`. -/
private noncomputable def boxH (x : R3) : Fin 3 → ℂ := ![0, ((x 2 : ℝ) : ℂ), 0]

private lemma differentiable_boxH : Differentiable ℝ boxH := by
  rw [differentiable_pi]
  intro j
  fin_cases j
  · simp [boxH]
  · simp only [boxH]
    exact (Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ)).differentiable
  · simp [boxH]

private lemma curl_boxH (x : R3) : phasorCurl boxH x = ![-1, 0, 0] := by
  ext j
  fin_cases j <;> simp [phasorCurl, phasorPartial, boxH, fderiv_coordC]

private lemma unitBox_subset :
    Icc (0 : R3) (WithLp.toLp 2 (fun _ => (1 : ℝ))) ⊆ Metric.closedBall 0 2 := by
  intro x hx
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => ⟨by simpa using hx.1 i, by simpa using hx.2 i⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [h0 0, h0 1, h0 2]

example :
    (∫ _x in Icc (0 : R3) (WithLp.toLp 2 (fun _ => (1 : ℝ))),
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - ex ⬝ᵥ ![-1, 0, 0]) = 1 :=
  lorentz_reciprocity_finite_domain 0 (fun _ => 1) (fun _ => 1)
    (fun _ => ex) (fun _ => 0) (fun _ => 0) (fun _ => 0) boxH (fun _ => ![-1, 0, 0]) _ _
    (fun i => by simp)
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) differentiable_boxH
    (by intro x; simp [curl_const]) (by intro x; simp [curl_const])
    (by intro x; simp [curl_const]) (by intro x; simp [curl_boxH])
    ((integrableOn_const (C := (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - ex ⬝ᵥ ![-1, 0, 0])
      (measure_closedBall_lt_top (x := (0 : R3)) (r := 2)).ne).mono_set unitBox_subset)
    1 (by
      rw [Fin.sum_univ_three]
      simp [reciprocityFlux, boxH, ex, cross_apply]
      rw [measureReal_def, Real.volume_Icc_pi_toReal (a := fun _ => (0 : ℝ)) (b := fun _ => 1)
        (fun _ => zero_le_one)]
      simp)

end Coelestis.Electromagnetism
