import AxQM.Postulates.API.Fidelity
import ToMathlib.Analysis.InnerProductSpace.PolarUnitary

/-!
# QI-10 · Uhlmann overlap for arbitrary finite-dimensional density operators

Use coefficient operators P from a common ancillary space into the system.
The marginal is P P† and the overlap is the Hilbert–Schmidt pairing. Two Gram
replacements identify the trace norm of P† Q with AxQM root fidelity. A unitary
polar factor then aligns the amplitudes, even for singular noncommuting states.
No invertibility or simultaneous diagonalization is assumed.
-/

set_option autoImplicit false
open AxQM ContinuousLinearMap
open scoped InnerProductSpace

namespace Coelestis.QuantumInformation

variable {S : QSystem}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [CompleteSpace F]

private lemma uhlmann_absoluteValue_eq_sqrt
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] [CompleteSpace K] (A : F →L[ℂ] K) :
    A.absoluteValue = cfc Real.sqrt (A.adjoint ∘L A) := by
  rw [← A.absoluteValue_sq, ← ContinuousLinearMap.mul_def,
    cfc_real_sqrt_mul_self_eq_self_of_nonneg A.absoluteValue_nonneg]

private lemma uhlmann_replace {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [FiniteDimensional ℂ G] [CompleteSpace G] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
    (P : F →L[ℂ] E) (R : G →L[ℂ] E) (Q : H →L[ℂ] E)
    (h : P ∘L P.adjoint = R ∘L R.adjoint) :
    (P.adjoint ∘L Q).traceNorm = (R.adjoint ∘L Q).traceNorm := by
  have gram : (P.adjoint ∘L Q).adjoint ∘L (P.adjoint ∘L Q) =
      (R.adjoint ∘L Q).adjoint ∘L (R.adjoint ∘L Q) := by
    simp only [adjoint_comp, adjoint_adjoint, comp_assoc]
    rw [← comp_assoc P, h, comp_assoc R]
  rw [← traceNorm_absoluteValue (P.adjoint ∘L Q), ← traceNorm_absoluteValue (R.adjoint ∘L Q),
    uhlmann_absoluteValue_eq_sqrt (P.adjoint ∘L Q),
    uhlmann_absoluteValue_eq_sqrt (R.adjoint ∘L Q), gram]

/-- Ancillary dimension does not affect the trace norm of the cross product. -/
theorem uhlmann_cross_norm (ρ σ : AxQM.State S) (P Q : F →L[ℂ] S.space)
    (hp : P ∘L P.adjoint = ρ.op) (hq : Q ∘L Q.adjoint = σ.op) :
    (P.adjoint ∘L Q).traceNorm = ρ.fidelity σ := by
  have hr := cfc_sqrt_comp_adjoint_eq_self_of_nonneg ρ.isDensity.nonneg
  have hs := cfc_sqrt_comp_adjoint_eq_self_of_nonneg σ.isDensity.nonneg
  rw [uhlmann_replace P _ Q (hp.trans hr.symm), ← traceNorm_adjoint, adjoint_comp,
    adjoint_adjoint, uhlmann_replace Q _ _ (hq.trans hs.symm), σ.adjoint_cfc_sqrt_op,
    ρ.fidelity_comm σ, σ.fidelity_eq_traceNorm ρ]
  <;> rfl

/-- Any two coefficient purifications in the same ancilla obey the overlap bound. -/
theorem uhlmann_overlap_le (ρ σ : AxQM.State S) (P Q : F →L[ℂ] S.space)
    (hp : P ∘L P.adjoint = ρ.op) (hq : Q ∘L Q.adjoint = σ.op) :
    ‖Q.hsPairing P‖ ≤ ρ.fidelity σ := by
  have h := (P.adjoint ∘L Q).norm_hsPairing_le_traceNorm_of_opNorm_le_one
    (W := ContinuousLinearMap.id ℂ F) ContinuousLinearMap.norm_id_le
  rw [ContinuousLinearMap.hsPairing_eq, adjoint_id, id_comp, uhlmann_cross_norm ρ σ P Q hp hq] at h
  exact h

/-- Rotate the first purification on its ancillary side while fixing the second. -/
theorem uhlmann_overlap_align (ρ σ : AxQM.State S) (P Q : F →L[ℂ] S.space)
    (hp : P ∘L P.adjoint = ρ.op) (hq : Q ∘L Q.adjoint = σ.op) :
    ∃ U ∈ unitary (F →L[ℂ] F), (P ∘L U) ∘L (P ∘L U).adjoint = ρ.op ∧
      ‖Q.hsPairing (P ∘L U)‖ = ρ.fidelity σ := by
  let A := P.adjoint ∘L Q
  obtain ⟨U, hu, hf⟩ := A.exists_mem_unitary_eq_comp_absoluteValue
  have hleft : U.adjoint ∘L U = ContinuousLinearMap.id ℂ F := Unitary.star_mul_self_of_mem hu
  have hright : U ∘L U.adjoint = ContinuousLinearMap.id ℂ F := Unitary.mul_star_self_of_mem hu
  have hm : (P ∘L U) ∘L (P ∘L U).adjoint = ρ.op := by
    rw [adjoint_comp, comp_assoc, ← comp_assoc U, hright, id_comp, hp]
  refine ⟨U, hu, hm, le_antisymm (uhlmann_overlap_le ρ σ _ Q hm hq) ?_⟩
  have he : (P ∘L U).adjoint ∘L Q = A.absoluteValue := by
    rw [adjoint_comp, comp_assoc]
    change U.adjoint ∘L A = _
    calc
      _ = U.adjoint ∘L (U ∘L A.absoluteValue) := congrArg (fun B : F →L[ℂ] F => U.adjoint ∘L B) hf
      _ = _ := by rw [← comp_assoc, hleft, id_comp]
  rw [ContinuousLinearMap.hsPairing_eq, he, ← uhlmann_cross_norm ρ σ P Q hp hq]
  change A.traceNorm ≤ _
  rw [← traceNorm_absoluteValue A, traceNorm_eq_re_trace_of_isPositive A.absoluteValue_isPositive]
  exact RCLike.re_le_norm _

/-- A copy of the system suffices for attainment, including rank-deficient states. -/
theorem uhlmann_overlap_attained (ρ σ : AxQM.State S) :
    ∃ P Q : S.space →L[ℂ] S.space, P ∘L P.adjoint = ρ.op ∧
      Q ∘L Q.adjoint = σ.op ∧ ‖Q.hsPairing P‖ = ρ.fidelity σ := by
  have hp := cfc_sqrt_comp_adjoint_eq_self_of_nonneg ρ.isDensity.nonneg
  have hq := cfc_sqrt_comp_adjoint_eq_self_of_nonneg σ.isDensity.nonneg
  obtain ⟨U, _, hm, he⟩ := uhlmann_overlap_align ρ σ _ _ hp hq
  exact ⟨_, _, hm, hq, he⟩

end Coelestis.QuantumInformation
