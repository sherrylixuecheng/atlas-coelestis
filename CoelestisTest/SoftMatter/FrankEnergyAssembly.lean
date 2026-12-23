import Coelestis.SoftMatter.FrankEnergyAssembly

/-! PS-15 · Tests for the Frank energy assembly: the splay-only density is transversely
invariant, known bend and frame values for n = e₃, and the box-energy headline for the
uniform director n ≡ e₃ on the unit cube. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Matrix MeasureTheory Set

/-- The splay-only quadratic: coefficient 1 on s², all others zero. -/
private def frankSplayOnly : FrankQuadraticCoefficients :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The splay-only density is invariant under transverse orthogonal frame changes. -/
private theorem frankSplayOnly_invariant : FrankAlignedOrthogonalInvariant frankSplayOnly := by
  intro R A hOrthogonal hAxis hTangent
  have hCol (i : Fin 3) : R i 2 = if i = 2 then 1 else 0 := by
    have h := congrFun hAxis i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hRow := congrFun (congrFun hOrthogonal 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    hCol] at hRow
  norm_num at hRow
  have h20 : R 2 0 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have h21 : R 2 1 = 0 := by nlinarith [sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  have hRR : Rᵀ * R = 1 := mul_eq_one_comm.mp hOrthogonal
  have hTrace : (R * A * Rᵀ).trace = A.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR, Matrix.one_mul]
  have hB22 : (R * A * Rᵀ) 2 2 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, h20, h21, hCol, hTangent]
  have hT : (R * A * Rᵀ) 0 0 + (R * A * Rᵀ) 1 1 = A 0 0 + A 1 1 := by
    have h := hTrace
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hTangent] at h
    linarith
  simp only [frankAlignedDensity, frankQuadratic, frankSplayOnly, hT, zero_mul, add_zero]

/-- Known answer: for n = e₃ and a gradient whose only entry is ∂₃n₁ = 1, the bend is 1. -/
example : frankBendSq (Pi.single 2 1) !![0, 0, 1; 0, 0, 0; 0, 0, 0] = 1 := by
  simp [frankBendSq, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]

/-- Known answer: the chosen director frame for n = e₃ sends e₃ to e₃, and the identity is
an admissible frame. -/
example : frankDirectorFrame (Pi.single 2 1) *ᵥ Pi.single 2 1 = Pi.single 2 1 ∧
    (1 : Matrix (Fin 3) (Fin 3) ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 ∧
    (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single 2 1 = Pi.single 2 1 :=
  ⟨(frankDirectorFrame_spec _ (by simp [dotProduct, Fin.sum_univ_three])).2, by simp, Matrix.one_mulVec _⟩

/-- The uniform director field n ≡ e₃. -/
private def frankUniformDirector : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ => Pi.single 2 1

/-- Its (zero) gradient field. -/
private def frankZeroGradient : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 0

/-- Non-vacuity of the headline: the uniform director n ≡ e₃ with zero gradient on the unit
cube satisfies every hypothesis, for the transversely invariant splay-only density. -/
example : (∫ x in Icc (0 : Fin 3 → ℝ) 1,
      frankEnergyDensity frankSplayOnly (frankUniformDirector x) (frankZeroGradient x)) =
    (∫ x in Icc (0 : Fin 3 → ℝ) 1,
      (frankSplayOnly.ss + frankSplayOnly.xx) * (frankZeroGradient x).trace ^ 2 +
      (frankSplayOnly.tt + frankSplayOnly.xx) *
        frankTwistSq (frankUniformDirector x) (frankZeroGradient x) +
      frankSplayOnly.ee * frankBendSq (frankUniformDirector x) (frankZeroGradient x)) -
    2 * frankSplayOnly.xx * ∑ j : Fin 3,
      ((∫ x in Icc ((0 : Fin 3 → ℝ) ∘ j.succAbove) ((1 : Fin 3 → ℝ) ∘ j.succAbove),
        frankSaddleSplayCurrent (frankUniformDirector (j.insertNth ((1 : Fin 3 → ℝ) j) x))
          (frankZeroGradient (j.insertNth ((1 : Fin 3 → ℝ) j) x)) j) -
      (∫ x in Icc ((0 : Fin 3 → ℝ) ∘ j.succAbove) ((1 : Fin 3 → ℝ) ∘ j.succAbove),
        frankSaddleSplayCurrent (frankUniformDirector (j.insertNth ((0 : Fin 3 → ℝ) j) x))
          (frankZeroGradient (j.insertNth ((0 : Fin 3 → ℝ) j) x)) j)) :=
  frank_energy_box frankSplayOnly frankSplayOnly_invariant 0 1 zero_le_one
    frankUniformDirector frankZeroGradient (fun _ _ => 0) (fun _ _ _ => 0)
    (fun _ => by simp [frankUniformDirector, dotProduct, Fin.sum_univ_three])
    (fun _ _ => hasFDerivAt_const _ _) (fun _ _ _ => hasFDerivAt_const _ _)
    (fun _ _ _ => by simp [frankZeroGradient]) (fun _ _ _ _ => rfl)
    (by simp [frankSaddleDensity, frankZeroGradient])
    (by simp [frankTwistSq, frankBendSq, frankZeroGradient])

/-! ### A splay–bend unit director with non-zero gradient

`n(x) = (cos x₀, sin x₀, 0)` is a unit field with gradient `A₀₀ = −sin x₀`, `A₁₀ = cos x₀`
(all other entries zero), so `nᵀA = 0`, `tr A = −sin x₀` and the bend `|A n|² = cos² x₀`. -/

/-- The rotating director. -/
private noncomputable def rotN (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos (y 0), Real.sin (y 0), 0]

/-- Its gradient `A i j = ∂ⱼ nᵢ`. -/
private noncomputable def rotA (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.sin (y 0), 0, 0; Real.cos (y 0), 0, 0; 0, 0, 0]

/-- The coordinate projection `x ↦ x₀`. -/
private noncomputable def pr0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

@[simp] private theorem pr0_apply (v : Fin 3 → ℝ) : pr0 v = v 0 := rfl

/-- Componentwise derivatives of `n`. -/
private noncomputable def rotDn (x : Fin 3 → ℝ) : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ![(-Real.sin (x 0)) • pr0, Real.cos (x 0) • pr0, 0]

/-- Derivatives of the gradient entries. -/
private noncomputable def rotDA (x : Fin 3 → ℝ) : Fin 3 → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ![![(-Real.cos (x 0)) • pr0, 0, 0],
    ![(-Real.sin (x 0)) • pr0, 0, 0], ![0, 0, 0]]

private theorem rotN_unit (x : Fin 3 → ℝ) : rotN x ⬝ᵥ rotN x = 1 := by
  simp [rotN, dotProduct, Fin.sum_univ_three, ← sq, Real.cos_sq_add_sin_sq]

private theorem rotN_hasFDerivAt (x : Fin 3 → ℝ) (i : Fin 3) :
    HasFDerivAt (fun y => rotN y i) (rotDn x i) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (pr0) x :=
    hasFDerivAt_apply 0 x
  fin_cases i
  · simpa [rotN, rotDn] using h0.cos
  · simpa [rotN, rotDn] using h0.sin
  · simpa [rotN, rotDn] using hasFDerivAt_const (0 : ℝ) x

private theorem rotA_hasFDerivAt (x : Fin 3 → ℝ) (i j : Fin 3) :
    HasFDerivAt (fun y => rotA y i j) (rotDA x i j) x := by
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (pr0) x :=
    hasFDerivAt_apply 0 x
  have hs : HasFDerivAt (fun y : Fin 3 → ℝ => -Real.sin (y 0)) ((-Real.cos (x 0)) • pr0) x := by
    convert h0.sin.neg using 1
    ext v
    simp
  have hc : HasFDerivAt (fun y : Fin 3 → ℝ => Real.cos (y 0)) ((-Real.sin (x 0)) • pr0) x :=
    h0.cos
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hs
    | exact hc
    | exact hasFDerivAt_const _ x

/-- Known answer: at `x₀ = π/2` the splay-only Frank density of the rotating director is
`(tr A)² = sin²(π/2) = 1` (frame-free classification). -/
example : frankEnergyDensity frankSplayOnly (rotN ![Real.pi / 2, 0, 0])
    (rotA ![Real.pi / 2, 0, 0]) = 1 := by
  have h := (frank_orthogonal_classification frankSplayOnly frankSplayOnly_invariant
    (rotN ![Real.pi / 2, 0, 0]) (rotA ![Real.pi / 2, 0, 0]) (rotN_unit _) (by
      ext j; fin_cases j <;>
        simp [rotN, rotA, Matrix.vecMul, dotProduct, Fin.sum_univ_three])).2.2
  rw [h]
  simp [frankSplayOnly, rotA, Matrix.trace, Fin.sum_univ_three]

/-- Headline with a non-zero gradient: every hypothesis of `frank_energy_box` holds for the
rotating unit director on the unit cube (tangency, commuting second partials, integrability). -/
example : (∫ x in Icc (0 : Fin 3 → ℝ) 1, frankEnergyDensity frankSplayOnly (rotN x) (rotA x)) =
    (∫ x in Icc (0 : Fin 3 → ℝ) 1,
      (frankSplayOnly.ss + frankSplayOnly.xx) * (rotA x).trace ^ 2 +
      (frankSplayOnly.tt + frankSplayOnly.xx) * frankTwistSq (rotN x) (rotA x) +
      frankSplayOnly.ee * frankBendSq (rotN x) (rotA x)) -
    2 * frankSplayOnly.xx * ∑ j : Fin 3,
      ((∫ x in Icc ((0 : Fin 3 → ℝ) ∘ j.succAbove) ((1 : Fin 3 → ℝ) ∘ j.succAbove),
        frankSaddleSplayCurrent (rotN (j.insertNth ((1 : Fin 3 → ℝ) j) x))
          (rotA (j.insertNth ((1 : Fin 3 → ℝ) j) x)) j) -
      (∫ x in Icc ((0 : Fin 3 → ℝ) ∘ j.succAbove) ((1 : Fin 3 → ℝ) ∘ j.succAbove),
        frankSaddleSplayCurrent (rotN (j.insertNth ((0 : Fin 3 → ℝ) j) x))
          (rotA (j.insertNth ((0 : Fin 3 → ℝ) j) x)) j)) :=
  frank_energy_box frankSplayOnly frankSplayOnly_invariant 0 1 zero_le_one
    rotN rotA rotDn rotDA rotN_unit rotN_hasFDerivAt rotA_hasFDerivAt
    (fun x i j => by fin_cases i <;> fin_cases j <;> simp [rotDn, rotA])
    (fun x i j k => by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rotDA])
    (by
      refine Continuous.integrableOn_Icc ?_
      simp only [frankSaddleDensity, rotA, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_three]
      simp; fun_prop)
    (by
      refine Continuous.integrableOn_Icc ?_
      simp only [frankSplayOnly, frankTwistSq, frankBendSq, rotA, rotN, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp; fun_prop)

end Coelestis.SoftMatter
