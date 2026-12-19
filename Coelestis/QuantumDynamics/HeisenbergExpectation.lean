import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# QD-28 · Heisenberg commutator as the expectation-value derivative

In a finite-dimensional complex state space and units with ℏ = 1, take a
Schrödinger trajectory for a fixed Hermitian Hamiltonian and a time-independent
linear observable. Differentiate the inner product and use Hermiticity to move
the Hamiltonian from the bra onto the ket. The resulting derivative is the
expectation of i[H, A]. No assumption of a specific chain, position operator
or trajectory origin is required. Orthogonalization time is outside this result.
-/

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace

/-- Schrödinger evolution yields the Heisenberg derivative of an expectation. -/
theorem heisenberg_expectation_hasDerivAt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H A : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ψ : ℝ → V} {t : ℝ}
    (hψ : HasDerivAt ψ (-(Complex.I • H (ψ t))) t) :
    HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ)
      ⟪ψ t, Complex.I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ t := by
  have hA := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
  have hDeriv := hψ.inner ℂ hA
  convert hDeriv using 1
  · rfl
  · change ⟪ψ t, Complex.I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ =
      ⟪ψ t, A (-(Complex.I • H (ψ t)))⟫_ℂ + ⟪-(Complex.I • H (ψ t)), A (ψ t)⟫_ℂ
    have hHerm : ⟪H (ψ t), A (ψ t)⟫_ℂ = ⟪ψ t, H (A (ψ t))⟫_ℂ :=
      hH (ψ t) (A (ψ t))
    simp [inner_smul_left, inner_smul_right, inner_sub_right, hHerm]
    ring

end Coelestis.QuantumDynamics
