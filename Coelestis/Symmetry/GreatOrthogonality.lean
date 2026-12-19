import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Great orthogonality of matrix coefficients (SY-18)

Let a finite group act on finite-dimensional complex inner-product spaces by irreducible
representations. In orthonormal bases, the unnormalized sum of the conjugate of one
matrix coefficient times another vanishes for inequivalent representations when the
conjugated representation preserves the inner product. Within one unitary representation
and one basis, the sum is the group order divided by the dimension times the row and
column Kronecker deltas.

The proof averages a rank-one operator over the group to obtain an intertwiner and
uses Schur's lemma. In the self case, trace invariance fixes the scalar.
This formulation concerns finite groups and does not address completeness.
-/

set_option autoImplicit false

open scoped BigOperators ComplexConjugate InnerProductSpace
open Representation

namespace Coelestis.Symmetry

variable {G V W ι κ : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private noncomputable def sumConjugates
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (T : V →ₗ[ℂ] W) :
    IntertwiningMap ρ σ where
  toLinearMap := ∑ g : G, σ g ∘ₗ T ∘ₗ ρ g⁻¹
  isIntertwining' h := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    calc
      (∑ g : G, σ g (T (ρ g⁻¹ (ρ h x)))) =
          ∑ g : G, σ (h * g) (T (ρ (h * g)⁻¹ (ρ h x))) :=
        (Equiv.sum_comp (Equiv.mulLeft h) (fun g => σ g (T (ρ g⁻¹ (ρ h x))))).symm
      _ = ∑ g : G, σ h (σ g (T (ρ g⁻¹ x))) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
        rw [map_mul, mul_apply_eq_comp]

private theorem sum_matrixCoeff_eq_inner_sumConjugates
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ) (x y : V) (z w : W) :
    (∑ g : G, conj ⟪x, ρ g y⟫_ℂ * ⟪z, σ g w⟫_ℂ) =
      ⟪z, sumConjugates ρ σ (InnerProductSpace.rankOne ℂ w y).toLinearMap x⟫_ℂ := by
  change _ = ⟪z, (∑ g : G, σ g ∘ₗ (InnerProductSpace.rankOne ℂ w y).toLinearMap ∘ₗ ρ g⁻¹) x⟫_ℂ
  simp only [LinearMap.sum_apply, inner_sum, LinearMap.comp_apply,
    InnerProductSpace.toLinearMap_rankOne, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
    map_smul, inner_smul_right]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := hρ g y (ρ g⁻¹ x)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  rw [← h, inner_conj_symm]

variable [Fintype ι] [Fintype κ]

/-- Matrix coefficients of inequivalent irreducible representations are orthogonal when
the conjugated representation preserves the inner product. -/
theorem sum_matrixCoeff_mul_conj_eq_zero
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible] [σ.IsIrreducible]
    [IsEmpty (ρ.Equiv σ)] (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (b : OrthonormalBasis ι ℂ V) (c : OrthonormalBasis κ ℂ W) (i j : ι) (k l : κ) :
    (∑ g : G, conj ⟪b i, ρ g (b j)⟫_ℂ * ⟪c k, σ g (c l)⟫_ℂ) = 0 := by
  rw [sum_matrixCoeff_eq_inner_sumConjugates ρ σ hρ]
  rw [Subsingleton.elim (sumConjugates ρ σ _) 0]
  simp

open scoped Classical in
/-- In one unitary irrep, the coefficient norms squared are the group order divided by
the representation dimension. Distinct coefficients in the same basis are orthogonal. -/
theorem sum_matrixCoeff_mul_conj_eq_kronecker
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (b : OrthonormalBasis ι ℂ V) (i j k l : ι) :
    (∑ g : G, conj ⟪b i, ρ g (b j)⟫_ℂ * ⟪b k, ρ g (b l)⟫_ℂ) =
      if i = k ∧ j = l then (Fintype.card G : ℂ) / Module.finrank ℂ V else 0 := by
  rw [sum_matrixCoeff_eq_inner_sumConjugates ρ ρ hρ]
  let T := (InnerProductSpace.rankOne ℂ (b l) (b j)).toLinearMap
  let A := sumConjugates ρ ρ T
  change ⟪b k, A (b i)⟫_ℂ = _
  obtain ⟨a, ha⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 A
  have hA : A.toLinearMap = a • LinearMap.id := by
    ext x
    simpa using (congrArg (fun φ : IntertwiningMap ρ ρ => φ x) ha).symm
  have htrace : LinearMap.trace ℂ V A.toLinearMap =
      (Fintype.card G : ℂ) * ⟪b j, b l⟫_ℂ := by
    change LinearMap.trace ℂ V (∑ g : G, ρ g ∘ₗ T ∘ₗ ρ g⁻¹) = _
    rw [map_sum]
    calc
      _ = ∑ _g : G, LinearMap.trace ℂ V T := by
        refine Finset.sum_congr rfl fun g _ => ?_
        change LinearMap.trace ℂ V (ρ g * (T * ρ g⁻¹)) = _
        rw [LinearMap.trace_mul_cycle', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = _ := by simp [T, InnerProductSpace.trace_rankOne, nsmul_eq_mul]
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    have : Nonempty ι := ⟨i⟩
    rw [Module.finrank_eq_card_basis b.toBasis]
    exact_mod_cast Fintype.card_ne_zero
  have ha' : a = ((Fintype.card G : ℂ) * ⟪b j, b l⟫_ℂ) / Module.finrank ℂ V := by
    apply (eq_div_iff hdim).2
    simpa [hA, LinearMap.trace_id, smul_eq_mul] using htrace
  change ⟪b k, A.toLinearMap (b i)⟫_ℂ = _
  rw [hA, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, ha']
  simp only [OrthonormalBasis.inner_eq_ite]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]

end Coelestis.Symmetry
