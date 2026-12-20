import CoelestisStatements.QuantumFieldTheory.BRSTGaugePolynomial
import CoelestisStatements.QuantumFieldTheory.AffineFaddeevPopov

/-!
# QF-27 · Oriented ghost determinant and the gauge-fixing fermion

After saturating the antighost slots in a fixed order, the remaining ghost
product is the wedge of the rows of the response matrix. Any normalized
linear extraction of the top ghost degree gives its signed determinant,
including at singular matrices. This is not the absolute Jacobian unless
the orientation is positive. We do not construct a measure on field space.

Use s(bar c) = B and sB = 0. For an even gauge condition F, the auxiliary
term may be included in F. Its BRST variation is the ghost response.
The signed Leibniz rule makes the resulting fixing term exact and closed.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.QuantumFieldTheory

/-- Top-degree coefficient in the standard ordered ghost basis. -/
noncomputable def ghostTop (n : ℕ) : (⋀[ℝ]^n (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv (Pi.basisFun ℝ (Fin n)).det

theorem ghostTop_normalized (n : ℕ) :
    ghostTop n (exteriorPower.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))) = 1 := by
  rw [ghostTop, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_self]

/-- The orientation is fixed by assigning the ordered standard wedge value one. -/
theorem ghost_response_determinant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (I : (⋀[ℝ]^n (Fin n → ℝ)) →ₗ[ℝ] ℝ)
    (hI : I (exteriorPower.ιMulti ℝ n (Pi.basisFun ℝ (Fin n))) = 1) :
    I (exteriorPower.ιMulti ℝ n (fun i j => M i j)) = M.det := by
  let e := Pi.basisFun ℝ (Fin n)
  let f := I.compAlternatingMap (exteriorPower.ιMulti ℝ n)
  have hf : f e = 1 := hI
  have ht : e.toMatrix (fun i j => M i j) = M.transpose := by
    ext i j
    simp [e, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  change f (fun i j => M i j) = _
  rw [f.eq_smul_basis_det e, hf, one_smul, Module.Basis.det_apply, ht,
    Matrix.det_transpose]

/-- For a family of odd antighosts, the variation of the gauge fermion is
the multiplier term minus the ghost term. Nilpotency on the conditions and
the antighost doublets gives invariance of their sum. -/
theorem brst_gauge_fixing_exact {R ι : Type*} [Ring R] [Fintype ι]
    (s : R →+ R) (graded : Bool → Set R)
    (degree : ∀ (p : Bool) {x : R}, x ∈ graded p → s x ∈ graded (!p))
    (rule : ∀ (p : Bool) {x : R}, x ∈ graded p → ∀ y : R,
      s (x * y) = if p then s x * y - x * s y else s x * y + x * s y)
    (bar B F : ι → R) (hbar : ∀ i, bar i ∈ graded true)
    (hB : ∀ i, s (bar i) = B i) (haux : ∀ i, s (B i) = 0)
    (hF : ∀ i, s (s (F i)) = 0) :
    s (∑ i, bar i * F i) = (∑ i, (B i * F i - bar i * s (F i))) ∧
      s (∑ i, (B i * F i - bar i * s (F i))) = 0 := by
  have he : s (∑ i, bar i * F i) = ∑ i, (B i * F i - bar i * s (F i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [rule true (hbar i), if_pos rfl, hB]
  refine ⟨he, ?_⟩
  rw [← he, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [brst_square_mul s graded degree rule true (hbar i), hB, haux, hF,
    zero_mul, mul_zero, add_zero]

/-- In the affine slice model a signed ghost insertion returns the orientation
of the slice. A reflected gauge coordinate reverses this sign. -/
theorem ghost_affine_insertion {n : ℕ} (L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (c : Fin n → ℝ) (w : (Fin n → ℝ) → ℝ)
    (hw : (∫ y, w y) = 1) :
    ghostTop n (exteriorPower.ιMulti ℝ n (fun i j => LinearMap.toMatrix' L.toLinearMap i j)) *
      (∫ g, w (L g + c)) = if 0 < LinearMap.det L.toLinearMap then 1 else -1 := by
  rw [ghost_response_determinant (LinearMap.toMatrix' L.toLinearMap) _ (ghostTop_normalized n),
    LinearMap.det_toMatrix']
  have h := affine_faddeevPopov_insertion MeasureTheory.volume L c w hw
  split
  next hp => rwa [abs_of_pos hp] at h
  next hn =>
    rw [abs_of_nonpos (le_of_not_gt hn), neg_mul] at h
    exact neg_eq_iff_eq_neg.mp h

end Coelestis.QuantumFieldTheory
