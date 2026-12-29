import Coelestis.QuantumInformation.NielsenAdaptiveMajorization
import Coelestis.QuantumInformation.NielsenPureOneWay

/-!
# Nielsen's theorem for finite adaptive pure-state protocols · QI-16

The two fixed local spaces are arbitrary finite-dimensional complex systems.
In standard orthonormal coordinates, put Bob's index on the rows and Alice's
on the columns, so that the tree's right Gram represents the transpose of
Alice's marginal. The entire tree produces the target ray if and only if
Alice's source marginal spectrum is majorized by the target marginal spectrum.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AxQM Matrix ContinuousLinearMap ThreeQubitMajorization
open scoped TensorProduct

/-- Joint-state coefficient matrix with Bob's basis on the rows and Alice's on the columns. -/
noncomputable def nielsenTreeCoefficients {S T : QSystem} (ψ : PureState (S ⊗ T)) :
    Matrix (Fin (Module.finrank ℂ T.space)) (Fin (Module.finrank ℂ S.space)) ℂ :=
  (LinearMap.toMatrix (stdOrthonormalBasis ℂ T.space).toBasis
    (stdOrthonormalBasis ℂ S.space).toBasis
    (TensorProduct.matricize (stdOrthonormalBasis ℂ T.space) ψ.vec).toLinearMap)ᵀ

private noncomputable abbrev basisMatrix {S T : QSystem} (A : S.space →L[ℂ] T.space) :
    Matrix (Fin (Module.finrank ℂ T.space)) (Fin (Module.finrank ℂ S.space)) ℂ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℂ S.space).toBasis
    (stdOrthonormalBasis ℂ T.space).toBasis A.toLinearMap

private theorem basisMatrix_comp {S T U : QSystem} (A : T.space →L[ℂ] U.space)
    (B : S.space →L[ℂ] T.space) : basisMatrix (A.comp B) = basisMatrix A * basisMatrix B := by
  unfold basisMatrix
  rw [ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.toMatrix_comp (stdOrthonormalBasis ℂ S.space).toBasis
    (stdOrthonormalBasis ℂ T.space).toBasis (stdOrthonormalBasis ℂ U.space).toBasis
    A.toLinearMap B.toLinearMap

private theorem basisMatrix_adjoint {S T : QSystem} (A : S.space →L[ℂ] T.space) :
    basisMatrix (adjoint A) = (basisMatrix A)ᴴ := by
  unfold basisMatrix
  rw [← adjoint_toLinearMap, LinearMap.toMatrix_adjoint]

private theorem basisMatrix_smul {S T : QSystem} (z : ℂ) (A : S.space →L[ℂ] T.space) :
    basisMatrix (z • A) = z • basisMatrix A := by
  unfold basisMatrix
  rw [ContinuousLinearMap.toLinearMap_smul, map_smul]

private theorem basisMatrix_sum {S T : QSystem} {ι : Type} [Fintype ι]
    (A : ι → S.space →L[ℂ] T.space) : basisMatrix (∑ i, A i) = ∑ i, basisMatrix (A i) := by
  unfold basisMatrix
  rw [ContinuousLinearMap.toLinearMap_sum, map_sum]

private theorem basisMatrix_one (S : QSystem) : basisMatrix (1 : S.space →L[ℂ] S.space) = 1 := by
  unfold basisMatrix
  rw [ContinuousLinearMap.toLinearMap_one, LinearMap.toMatrix_one]

private theorem rightGram_marginal {S T : QSystem} (ψ : PureState (S ⊗ T)) :
    (nielsenTreeCoefficients ψ)ᴴ * nielsenTreeCoefficients ψ =
      (basisMatrix ψ.toState.reducedLeft.op)ᵀ := by
  let P := TensorProduct.matricize (stdOrthonormalBasis ℂ T.space) ψ.vec
  have hP : ψ.toState.reducedLeft.op = P.comp (adjoint P) := by
    rw [State.reducedLeft_op, PureState.toState_op,
      LinearMap.toContinuousLinearMap_eq_iff_eq_toLinearMap]
    exact TensorProduct.partialTraceRight_rankOne_self _ _
  change (basisMatrix P)ᵀᴴ * (basisMatrix P)ᵀ = (basisMatrix ψ.toState.reducedLeft.op)ᵀ
  rw [hP, basisMatrix_comp, basisMatrix_adjoint, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

private theorem rightGram_trace {S T : QSystem} (ψ : PureState (S ⊗ T)) :
    ((nielsenTreeCoefficients ψ)ᴴ * nielsenTreeCoefficients ψ).trace.re = 1 := by
  rw [rightGram_marginal, Matrix.trace_transpose, ← LinearMap.trace_eq_matrix_trace,
    State.trace_op_eq_one, Complex.one_re]

private theorem rightGram_spectrum {S T : QSystem} (ψ : PureState (S ⊗ T)) :
    Multiset.map ψ.toState.reducedLeft.eigenvalueDist Finset.univ.val =
      Multiset.map (isHermitian_conjTranspose_mul_self (nielsenTreeCoefficients ψ)).eigenvalues₀
        Finset.univ.val := by
  refine Multiset.map_injective (Complex.ofReal_injective) ?_
  simp only [Multiset.map_map]
  let ρ := ψ.toState.reducedLeft
  have hChar : (ρ.op.toLinearMap).charpoly =
      ((nielsenTreeCoefficients ψ)ᴴ * nielsenTreeCoefficients ψ).charpoly := by
    rw [rightGram_marginal, Matrix.charpoly_transpose, LinearMap.charpoly_toMatrix]
  have hRoots := congrArg Polynomial.roots hChar
  rw [ρ.isDensity.isSymmetric.roots_charpoly_eq_eigenvalues rfl,
    (isHermitian_conjTranspose_mul_self (nielsenTreeCoefficients ψ)).roots_charpoly_eq_eigenvalues₀]
    at hRoots
  exact hRoots

private theorem sorted_majorize_iff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    _root_.Majorize hA.eigenvalues₀ hB.eigenvalues₀ ↔ ThreeQubitMajorization.Majorizes hA hB := by
  rw [majorize_iff_forall_largestKSum, ThreeQubitMajorization.Majorizes,
    re_trace_eq_sum_eigenvalues₀ hA, re_trace_eq_sum_eigenvalues₀ hB]
  constructor
  · rintro ⟨hsum, h⟩
    refine ⟨fun k => ?_, hsum⟩
    by_cases hk : k ≤ Fintype.card (Fin d)
    · simpa [kyFanSum, largestKSum_eq_sum_prefix_of_antitone hA.eigenvalues₀_antitone k hk,
        largestKSum_eq_sum_prefix_of_antitone hB.eigenvalues₀_antitone k hk, Finset.sum_filter]
        using h k
    · have hcard : Fintype.card (Fin d) ≤ k := Nat.le_of_lt (lt_of_not_ge hk)
      rw [kyFanSum_full hA k hcard, kyFanSum_full hB k hcard,
        re_trace_eq_sum_eigenvalues₀ hA, re_trace_eq_sum_eigenvalues₀ hB, hsum]
  · rintro ⟨h, hsum⟩
    refine ⟨hsum, fun k => ?_⟩
    by_cases hk : k ≤ Fintype.card (Fin d)
    · simpa [kyFanSum, largestKSum_eq_sum_prefix_of_antitone hA.eigenvalues₀_antitone k hk,
        largestKSum_eq_sum_prefix_of_antitone hB.eigenvalues₀_antitone k hk, Finset.sum_filter]
        using h k
    · have hcard : Fintype.card (Fin (Fintype.card (Fin d))) < k := by simpa using lt_of_not_ge hk
      rw [largestKSum_eq_zero _ hcard, largestKSum_eq_zero _ hcard]

private theorem matrix_majorize_iff {S T : QSystem} (ψ φ : PureState (S ⊗ T)) :
    ψ.toState.reducedLeft.Majorize φ.toState.reducedLeft ↔
      ThreeQubitMajorization.Majorizes
        (isHermitian_conjTranspose_mul_self (nielsenTreeCoefficients ψ))
        (isHermitian_conjTranspose_mul_self (nielsenTreeCoefficients φ)) :=
  (majorize_congr_multiset (rightGram_spectrum ψ) (rightGram_spectrum φ)).trans
    (sorted_majorize_iff _ _)

private theorem complete_matrix_measurement {S : QSystem} {ι : Type} [Fintype ι]
    (m : Measurement ι S) : ∑ j, (basisMatrix (m.op j))ᴴ * basisMatrix (m.op j) = 1 := by
  have h := congrArg (fun A : S.space →L[ℂ] S.space => basisMatrix A) m.complete
  simpa only [basisMatrix_sum, basisMatrix_comp, basisMatrix_adjoint, basisMatrix_one] using h

private theorem transposed_unitary_complete {T : QSystem} {A : T.space →L[ℂ] T.space}
    (hA : A ∈ unitary (T.space →L[ℂ] T.space)) :
    (basisMatrix A)ᵀᴴ * (basisMatrix A)ᵀ = 1 := by
  have h := congrArg (fun B : T.space →L[ℂ] T.space => (basisMatrix B)ᵀ)
    (Unitary.mul_star_self_of_mem hA)
  simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
    basisMatrix_comp, basisMatrix_adjoint, basisMatrix_one, Matrix.transpose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.transpose_one] using h

/-- The exact finite adaptive pure-state LOCC criterion on the same source and target states. -/
theorem nielsen_finite_adaptive_pure_iff {S T : QSystem} (ψ φ : PureState (S ⊗ T)) :
    ψ.toState.reducedLeft.Majorize φ.toState.reducedLeft ↔
      ∃ protocol : LOCCTree (Fin (Module.finrank ℂ T.space)) (Fin (Module.finrank ℂ S.space)),
        protocol.allLeavesOnRay (nielsenTreeCoefficients ψ) (nielsenTreeCoefficients φ) := by
  classical
  constructor
  · intro hMaj
    obtain ⟨ι, hι, m, p, W, _, _, hW, hBranch⟩ := (nielsen_pure_one_way_iff ψ φ).mp hMaj
    let := hι
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let N := fun j => basisMatrix (m.op (e j))
    let M := fun j => (basisMatrix (W (e j)))ᵀ
    have hN : ∑ j, (N j)ᴴ * N j = 1 := by
      calc
        _ = ∑ j, (basisMatrix (m.op j))ᴴ * basisMatrix (m.op j) :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = 1 := complete_matrix_measurement m
    have hM (j : Fin (Fintype.card ι)) : ∑ _ : Fin 1, (M j)ᴴ * M j = 1 := by
      simpa [M] using transposed_unitary_complete (hW (e j))
    refine ⟨.bob N hN (fun j => .alice (fun _ : Fin 1 => M j) (hM j) (fun _ => .leaf)), ?_⟩
    intro j k
    refine ⟨(Real.sqrt (p (e j)) : ℂ), ?_⟩
    have heq := congrArg (fun A : T.space →L[ℂ] S.space => (basisMatrix A)ᵀ) (hBranch (e j))
    simpa only [N, M, nielsenTreeCoefficients, basisMatrix_comp, basisMatrix_smul,
      Matrix.transpose_mul, Matrix.transpose_smul] using heq
  · rintro ⟨protocol, hLeaves⟩
    apply (matrix_majorize_iff ψ φ).mpr
    exact nielsen_of_adaptive_pure_protocol protocol _ _ (rightGram_trace ψ) (rightGram_trace φ)
      hLeaves

end Coelestis.QuantumInformation
