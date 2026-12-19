import QuantumInfo.Entropy.SSA
import QuantumInfo.Entropy.Relative

/-!
# Finite-dimensional von Neumann entropy identities

Landauer's bound (NE-13) and the quantum Singleton bound (QI-26) both use
these identities for product, classical, and maximally mixed states.
-/

set_option autoImplicit false

namespace CoelestisShared.VonNeumannEntropy

/-- Von Neumann entropy is additive on product states. -/
lemma prod {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂]
    [DecidableEq d₂] (ρ : MState d₁) (σ : MState d₂) : Sᵥₙ (ρ ⊗ᴹ σ) = Sᵥₙ ρ + Sᵥₙ σ := by
  have h := qMutualInfo_as_qRelativeEnt (ρ ⊗ᴹ σ)
  rw [MState.traceRight_prod_eq, MState.traceLeft_prod_eq, qRelEntropy_self] at h
  have h0 : qMutualInfo (ρ ⊗ᴹ σ) = 0 := EReal.coe_eq_zero.mp h
  simp only [qMutualInfo, MState.traceRight_prod_eq, MState.traceLeft_prod_eq] at h0
  linarith

/-- The entropy of a classical diagonal state is its Shannon entropy. -/
lemma ofClassical {d : Type*} [Fintype d] [DecidableEq d]
    (p : ProbDistribution d) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  rw [Sᵥₙ_eq_trace_cfc_negMulLog]
  have h_diag : (MState.ofClassical p).M = HermitianMat.diagonal ℂ (fun x => p x) := rfl
  rw [h_diag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp [Hₛ, H₁]

/-- The maximally mixed state has entropy equal to the logarithm of its dimension. -/
lemma uniform {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    Sᵥₙ (MState.uniform : MState d) = Real.log (Finset.univ.card (α := d)) := by
  rw [MState.uniform, ofClassical, Hₛ_uniform]

end CoelestisShared.VonNeumannEntropy
