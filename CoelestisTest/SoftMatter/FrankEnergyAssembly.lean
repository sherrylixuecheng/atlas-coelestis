import Coelestis.SoftMatter.FrankEnergyAssembly

/-! PS-15 · Tests for the Frank energy assembly: the splay-only density is transversely
invariant, known bend and frame values for n = e₃, and the box-energy headline for the
uniform director n ≡ e₃ on the unit cube. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Matrix MeasureTheory Set

/-- The splay-only quadratic: coefficient 1 on s², all others zero. -/
def frankSplayOnly : FrankQuadraticCoefficients :=
  ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The splay-only density is invariant under transverse orthogonal frame changes. -/
theorem frankSplayOnly_invariant : FrankAlignedOrthogonalInvariant frankSplayOnly := by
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
def frankUniformDirector : (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ => Pi.single 2 1

/-- Its (zero) gradient field. -/
def frankZeroGradient : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 0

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

end Coelestis.SoftMatter
