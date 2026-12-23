import Coelestis.Electromagnetism.ReciprocityBoxFlux

set_option autoImplicit false

open Coelestis.Electromagnetism MeasureTheory Matrix Set

/-! Tests for EL-56 (Maxwell reciprocity on Cartesian boxes). -/

private lemma phasorCurl_const (A : Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    phasorCurl (fun _ => A) x = 0 := by
  ext j
  fin_cases j <;> simp [phasorCurl, phasorPartial]

/-- Known answer: `E₁ = e₀`, `H₂ = e₁`, `E₂ = H₁ = 0` give the flux `e₀ × e₁ = e₂`. -/
example (x : EuclideanSpace ℝ (Fin 3)) :
    reciprocityFlux (fun _ => ![1, 0, 0]) (fun _ => 0) (fun _ => 0) (fun _ => ![0, 1, 0]) x =
      ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [reciprocityFlux, crossProduct]

/-- Witness at frequency `ω = 1` with `ε = μ = 1` (symmetric): two uniform electric fields
`E₁`, `E₂` with `H = 0`, driven by the currents `J = i E` that cancel the displacement current.
All hypotheses hold on any box; with no magnetic field the face fluxes vanish, so the theorem
gives a zero reaction integral. -/
example (a b : EuclideanSpace ℝ (Fin 3)) (hab : a ≤ b) (E₁ E₂ : Fin 3 → ℂ) :
    (∫ _x in Icc a b, E₂ ⬝ᵥ (Complex.I • E₁) - E₁ ⬝ᵥ (Complex.I • E₂)) = 0 := by
  have h := lorentz_reciprocity_box_flux 1 (fun _ => 1) (fun _ => 1)
    (fun _ => E₁) (fun _ => 0) (fun _ => Complex.I • E₁)
    (fun _ => E₂) (fun _ => 0) (fun _ => Complex.I • E₂) a b hab
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (differentiable_const _)
    (by simp [phasorCurl_const]) (by simp [phasorCurl_const])
    (by simp [phasorCurl_const]) (by simp [phasorCurl_const])
    (integrableOn_zero.congr_fun
      (fun x _ => by simp [dotProduct_comm E₂ E₁]) measurableSet_Icc)
  simpa [reciprocityFlux] using h

-- Static limit: constant source-free fields at zero frequency.
example (a b : EuclideanSpace ℝ (Fin 3)) (hab : a ≤ b)
    (E H : Fin 3 → ℂ) :
    (∫ _x in Icc a b, E ⬝ᵥ (0 : Fin 3 → ℂ) - E ⬝ᵥ (0 : Fin 3 → ℂ)) =
      ∑ i : Fin 3,
        ((∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux (fun _ => E) (fun _ => H) (fun _ => E) (fun _ => H)
            (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
        (∫ y in Icc (fun j => a (i.succAbove j)) (fun j => b (i.succAbove j)),
          reciprocityFlux (fun _ => E) (fun _ => H) (fun _ => E) (fun _ => H)
            (WithLp.toLp 2 (i.insertNth (a i) y)) i)) := by
  exact lorentz_reciprocity_box_flux 0 (fun _ => 0) (fun _ => 0)
    (fun _ => E) (fun _ => H) (fun _ => 0) (fun _ => E) (fun _ => H) (fun _ => 0) a b hab
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) (differentiable_const _)
    (by simp [phasorCurl_const]) (by simp [phasorCurl_const]) (by simp [phasorCurl_const])
    (by simp [phasorCurl_const]) (by simp)

/-! ### A non-degenerate witness with a non-zero reaction and a non-zero face flux

Static limit `ω = 0`, `ε = μ = 1` on the unit box `[0, 1]³`. Configuration 1 is the uniform field
`E₁ = e₀` with `H₁ = J₁ = 0`. Configuration 2 is the magnetostatic field `H₂ = x₂ e₁` with `E₂ = 0`,
driven by the current `J₂ = ∇ × H₂ = −e₀`. The reaction density `E₂ · J₁ − E₁ · J₂ = 1` is
non-zero everywhere; the flux `E₁ × H₂ = x₂ e₂` vanishes on the bottom face `x₂ = 0` and equals `1`
on the top face `x₂ = 1`. The theorem therefore evaluates the reaction integral over the box to the
known answer `1` (the box volume), read off from the faces. -/

private lemma fderiv_coord_C (j : Fin 3) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => ((y j : ℝ) : ℂ)) x v = ((v j : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ((y j : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The magnetostatic field `H₂ = x₂ e₁`. -/
private noncomputable def boxH (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![0, ((x 2 : ℝ) : ℂ), 0]

private lemma differentiable_boxH : Differentiable ℝ boxH := by
  rw [differentiable_pi]
  intro j
  fin_cases j
  · simp [boxH]
  · simp only [boxH]
    exact (Complex.ofRealCLM.comp
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).differentiable
  · simp [boxH]

/-- Known answer: `∇ × (x₂ e₁) = −e₀`. -/
private lemma phasorCurl_boxH (x : EuclideanSpace ℝ (Fin 3)) :
    phasorCurl boxH x = ![-1, 0, 0] := by
  ext j
  fin_cases j <;> simp [phasorCurl, phasorPartial, boxH, fderiv_coord_C]

/-- The unit box `[0, 1]³` lies in the closed ball of radius `2`. -/
private lemma unitBox_subset :
    Icc (0 : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (fun _ => (1 : ℝ))) ⊆
      Metric.closedBall 0 2 := by
  intro x hx
  have h0 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => ⟨by simpa using hx.1 i, by simpa using hx.2 i⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [h0 0, h0 1, h0 2]

/-- Known answer: the reaction integral over the unit box is `1`, obtained from the face fluxes. -/
example :
    (∫ _x in Icc (0 : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (fun _ => (1 : ℝ))),
      (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - ![1, 0, 0] ⬝ᵥ ![-1, 0, 0]) = 1 := by
  have hab : (0 : EuclideanSpace ℝ (Fin 3)) ≤ WithLp.toLp 2 (fun _ => (1 : ℝ)) :=
    fun i => by simp
  have h := lorentz_reciprocity_box_flux 0 (fun _ => 1) (fun _ => 1)
    (fun _ => ![1, 0, 0]) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) boxH (fun _ => ![-1, 0, 0]) _ _ hab
    (by simp) (by simp) (differentiable_const _) (differentiable_const _)
    (differentiable_const _) differentiable_boxH
    (by simp [phasorCurl_const]) (by simp [phasorCurl_const])
    (by simp [phasorCurl_const]) (by intro x; simp [phasorCurl_boxH])
    ((integrableOn_const (C := (0 : Fin 3 → ℂ) ⬝ᵥ (0 : Fin 3 → ℂ) - ![1, 0, 0] ⬝ᵥ ![-1, 0, 0])
      (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 2)).ne).mono_set
      unitBox_subset)
  rw [h, Fin.sum_univ_three]
  simp [reciprocityFlux, boxH, cross_apply]
  rw [measureReal_def, Real.volume_Icc_pi_toReal (a := fun _ => (0 : ℝ)) (b := fun _ => 1)
    (fun _ => zero_le_one)]
  simp
