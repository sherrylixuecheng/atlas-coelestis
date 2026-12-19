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

/-- Ancillary dimension does not affect the trace norm of the cross product. -/
theorem uhlmann_cross_norm (ρ σ : AxQM.State S) (P Q : F →L[ℂ] S.space)
    (hp : P ∘L P.adjoint = ρ.op) (hq : Q ∘L Q.adjoint = σ.op) :
    (P.adjoint ∘L Q).traceNorm = ρ.fidelity σ := by
  sorry

/-- Any two coefficient purifications in the same ancilla obey the overlap bound. -/
theorem uhlmann_overlap_le (ρ σ : AxQM.State S) (P Q : F →L[ℂ] S.space)
    (hp : P ∘L P.adjoint = ρ.op) (hq : Q ∘L Q.adjoint = σ.op) :
    ‖Q.hsPairing P‖ ≤ ρ.fidelity σ := by
  sorry

/-- Rotate the first purification on its ancillary side while fixing the second. -/
theorem uhlmann_overlap_align (ρ σ : AxQM.State S) (P Q : F →L[ℂ] S.space)
    (hp : P ∘L P.adjoint = ρ.op) (hq : Q ∘L Q.adjoint = σ.op) :
    ∃ U ∈ unitary (F →L[ℂ] F), (P ∘L U) ∘L (P ∘L U).adjoint = ρ.op ∧
      ‖Q.hsPairing (P ∘L U)‖ = ρ.fidelity σ := by
  sorry

/-- A copy of the system suffices for attainment, including rank-deficient states. -/
theorem uhlmann_overlap_attained (ρ σ : AxQM.State S) :
    ∃ P Q : S.space →L[ℂ] S.space, P ∘L P.adjoint = ρ.op ∧
      Q ∘L Q.adjoint = σ.op ∧ ‖Q.hsPairing P‖ = ρ.fidelity σ := by
  sorry

end Coelestis.QuantumInformation
