import QIT.Entanglement.PPT

/-!
# QI-99 · PPT sufficiency on the correlated two-qubit subspace

Assume a two-qubit density matrix is supported on the span of |00⟩ and |11⟩.
Its partial transpose has zero diagonal entries at |01⟩ and |10⟩. Positivity
of the partial transpose forces the corresponding columns to vanish and
therefore removes the original |00⟩⟨11| coherence and its adjoint. The remaining
populations give a convex mixture of the two product basis states. This is
the sufficiency direction for this family.
-/

namespace Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder NNReal

/-- One-qubit computational basis density matrix. -/
noncomputable def qubitBasisDensity (b : Bool) : State Bool where
  matrix := Matrix.diagonal (fun i => if i = b then (1 : ℂ) else 0)
  pos := Matrix.PosSemidef.diagonal (by intro i; change 0 ≤ (if i = b then (1 : ℂ) else 0); split <;> simp)
  trace_eq_one := by cases b <;> simp [Matrix.trace]

/-- A PPT density matrix supported on |00⟩ and |11⟩ is separable. -/
theorem correlated_qubit_ppt_isSeparable (ρ : State (Bool × Bool))
    (hSupport : ∀ x y : Bool × Bool, x.1 ≠ x.2 ∨ y.1 ≠ y.2 → ρ.matrix x y = 0)
    (hPPT : IsPPT ρ) : QIT.IsSeparable.{0, 0, 0} ρ := by
  let T := partialTransposeB ρ.matrix
  have hT : T.PosSemidef := hPPT
  have hOff (i j : Bool) (hij : i ≠ j) : ρ.matrix (i, i) (j, j) = 0 := by
    have hDiag : T (j, i) (j, i) = 0 := hSupport _ _ (Or.inl hij.symm)
    let e : Bool × Bool → ℂ := Pi.single (j, i) 1
    have hStar : star e = e := by ext k; simp [e, Pi.single_apply, apply_ite]
    have hForm : star e ⬝ᵥ T *ᵥ e = 0 := by
      rw [hStar]
      simpa [e, Matrix.mulVec_single_one, single_dotProduct] using hDiag
    have hCol := congrFun (hT.dotProduct_mulVec_zero_iff.mp hForm) (i, j)
    simpa [T, e, Matrix.mulVec_single_one] using hCol
  have hTrace := congrArg Complex.re ρ.trace_eq_one
  have h01 := hSupport (false, true) (false, true) (Or.inl (by decide))
  have h10 := hSupport (true, false) (true, false) (Or.inl (by decide))
  simp [Matrix.trace, Fintype.sum_prod_type, h01, h10] at hTrace
  let w : Bool → ℝ≥0 := fun b =>
    ⟨(ρ.matrix (b, b) (b, b)).re, (ρ.pos.diag_nonneg (i := (b, b))).1⟩
  have hw : w true + w false = 1 := by
    apply Subtype.ext
    exact hTrace
  let E : Ensemble Bool (Bool × Bool) :=
    { probs := w
      weights_sum := (Fintype.sum_bool w).trans hw
      states := fun b => (qubitBasisDensity b).prod (qubitBasisDensity b) }
  have hReal (b : Bool) : ((ρ.matrix (b, b) (b, b)).re : ℂ) = ρ.matrix (b, b) (b, b) := by
    apply Complex.ext
    · simp
    · simpa using (ρ.pos.diag_nonneg (i := (b,b))).2
  have hEq : E.averageState = ρ := by
    apply State.ext
    ext ⟨i, j⟩ ⟨k, l⟩
    change (∑ b, E.probs b • (E.states b).matrix) (i, j) (k, l) = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_bool]
    change (((w true : ℝ) : ℂ) * (E.states true).matrix (i, j) (k, l) +
      ((w false : ℝ) : ℂ) * (E.states false).matrix (i, j) (k, l)) = _
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [E, w, State.prod, qubitBasisDensity, Matrix.diagonal, hOff, hSupport]
    · exact hReal false
    · exact hReal true
  rw [← hEq]
  exact isSeparable_averageState E fun b => isSeparable_prod _ _

end Coelestis.QuantumInformation
