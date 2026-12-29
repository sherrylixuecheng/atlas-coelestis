import CoelestisStatements.Response.ClosedShellTDHFDrivenTangentLimit
import CoelestisStatements.Response.ClosedShellTDHFRetardedLaplace
import CoelestisStatements.Response.CoupledPerturbedHFPolarizability

/-!
# RS-09 · The actual driven TDHF one-body observable

In the finite canonical closed-shell model, measure a fixed real symmetric
one-body operator along the unique nonlinear projector trajectory driven
by a continuous source. The coupling derivative of the spin-doubled trace
pairs the retarded Casida position with the readout's virtual–occupied block.
If the source and readout coincide, the derivative is the causal Casida
convolution. The linear trace map carries the uniform matrix error to a
quadratic readout error on every finite forward window.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Closed-shell one-body expectation for a real probe and complex density
in a fixed orthonormal basis. The factor two counts both occupied spins. -/
noncomputable def closedShellTDHFOneBodyExpectation
    (W : Matrix (o ⊕ v) (o ⊕ v) ℝ) (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) : ℝ :=
  2 * (trace ((Matrix.of fun p q => (W p q : ℂ)) * D)).re

open scoped MatrixOrder in
/-- The coupling derivative of the actual nonlinear one-body readout is
the retarded Casida pairing. For self-readout it is the accepted causal
convolution, with the same spin normalization. -/
theorem closedShellTDHF_driven_observable_response
    (h0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (e : o ⊕ v → ℝ)
    (V : Matrix (o ⊕ v) (o ⊕ v) ℝ) (a : ℝ → ℝ)
    (h0Herm : h0.IsHermitian) (hERI : IsRealERI g) (hV : V.IsSymm) (ha : Continuous a)
    (hCanon : closedShellFock h0 (fun p q r s => (g p q r s : ℂ))
      (fromBlocks (1 : Matrix o o ℂ) 0 0 0) = diagonal (fun i => (e i : ℂ)))
    (hS : (closedShellTDHFBlockA e g - closedShellTDHFBlockB g).PosDef)
    (hP : (closedShellTDHFBlockA e g + closedShellTDHFBlockB g).PosDef) :
    let P := (fromBlocks (1 : Matrix o o ℂ) 0 0 0 : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    let h (η t : ℝ) := h0 + η • closedShellTDHFEnvelopePerturbation V a t
    let J := CFC.sqrt (closedShellTDHFBlockA e g - closedShellTDHFBlockB g)
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix (v × o) (v × o) ℝ := hC.eigenvectorUnitary
    let ν i := Real.sqrt (hC.eigenvalues i)
    let d := Uᵀ *ᵥ (J *ᵥ voBlock V)
    ∃ (D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (x y : ℝ → v × o → ℝ),
      IsClosedShellTDHFEnvelopeResponse e g V a x y ∧ D 0 = (fun _ => P) ∧
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      (∀ (W : Matrix (o ⊕ v) (o ⊕ v) ℝ), W.IsSymm → ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun η : ℝ => closedShellTDHFOneBodyExpectation W (D η t))
          (4 * (voBlock W ⬝ᵥ x t)) 0) ∧
      (∀ (W : Matrix (o ⊕ v) (o ⊕ v) ℝ), W.IsSymm → ∀ T : ℝ, 0 ≤ T →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
          |closedShellTDHFOneBodyExpectation W (D η t) - closedShellTDHFOneBodyExpectation W P -
            η * (4 * (voBlock W ⬝ᵥ x t))| ≤ C * η ^ 2) ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun η : ℝ => closedShellTDHFOneBodyExpectation V (D η t))
          (∫ s in (0 : ℝ)..t, rpaRetardedModalKernel ν d (t - s) * a s) 0 := by
  sorry

end Coelestis.Response
