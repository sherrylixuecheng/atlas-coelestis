import CoelestisStatements.Response.ClosedShellTDHFDrivenProjectorFlow
import CoelestisStatements.Response.ClosedShellTDHFRetardedResponse
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# RS-09 · Retarded tangent of the actual driven TDHF solution

In a fixed finite orthonormal basis, scale a continuous Hermitian
one-body drive around a canonical stationary closed-shell projector.
With real permutation-symmetric ERIs and strict Casida stability, the
zero-initial retarded Casida response is the coupling derivative of the
actual nonlinear projector flow. Comparison with the affine tangent
trajectory by Grönwall gives a quadratic error and a two-sided
difference-quotient bound uniform on each compact forward time window.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Metric Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator Topology NNReal

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- The actual nonlinear projector family has the retarded Casida tangent at
zero drive coupling. The divided error is uniform on every finite forward window. -/
theorem closedShellTDHF_driven_tangent_limit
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
    ∃ (D : ℝ → ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (x y : ℝ → v × o → ℝ),
      let Z (t : ℝ) := closedShellTDHFTangent (x t) (y t)
      IsClosedShellTDHFEnvelopeResponse e g V a x y ∧ D 0 = (fun _ => P) ∧
      (∀ η : ℝ, D η 0 = P ∧
        (∀ t, HasDerivAt (D η) (closedShellTDHFField (h η t) g (D η t)) t ∧
          (D η t).IsHermitian ∧ D η t * D η t = D η t) ∧
        (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ, D' 0 = P →
          (∀ t, HasDerivAt D' (closedShellTDHFField (h η t) g (D' t)) t) → D' = D η)) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
          ‖D η t - (P + η • Z t)‖ ≤ C * η ^ 2 ∧
          (η ≠ 0 → ‖η⁻¹ • (D η t - P) - Z t‖ ≤ C * |η|)) ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun η : ℝ => D η t) (Z t) 0 := by
  sorry

end Coelestis.Response
