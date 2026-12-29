import CoelestisStatements.Response.ClosedShellTDHFDrivenTangentLimit

/-!
# RS-09 · Quadratic virtual population in driven closed-shell TDHF

In the stationary occupied–virtual basis, the actual nonlinear projector
solution has a quadratic virtual population at weak drive coupling.
The coefficient is the squared Frobenius norm of the retarded Casida
virtual–occupied block. Hermiticity and idempotence give a trace identity
that upgrades the first-order matrix approximation to a cubic population
error on every compact forward time window. Population here is the trace
of the density projector on the virtual sector, in the one-spin convention.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

/-- Virtual trace of the density in the reference orbital decomposition. -/
noncomputable def closedShellTDHFVirtualPopulation (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) : ℝ :=
  ∑ p : v, (D (Sum.inr p) (Sum.inr p)).re

/-- Squared Frobenius norm of the virtual–occupied block. -/
noncomputable def closedShellTDHFVirtualOccupiedWeight (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) : ℝ :=
  ∑ p : v, ∑ i : o, ‖D (Sum.inr p) (Sum.inl i)‖ ^ 2

/-- The virtual trace of an orthogonal projector is the sum of the squared
Frobenius norms of its virtual–occupied and virtual–virtual blocks. -/
theorem closedShellTDHF_virtual_population_projector_identity
    (D : Matrix (o ⊕ v) (o ⊕ v) ℂ) (hHerm : D.IsHermitian) (hIdem : D * D = D) :
    closedShellTDHFVirtualPopulation D = closedShellTDHFVirtualOccupiedWeight D +
      ∑ p : v, ∑ q : v, ‖D (Sum.inr p) (Sum.inr q)‖ ^ 2 := by
  sorry

/-- The actual global nonlinear trajectory has retarded Casida virtual
population to quadratic order, with a uniform cubic remainder for signed
real coupling on every finite forward window. -/
theorem closedShellTDHF_driven_virtual_population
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
      ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∀ η : ℝ, |η| ≤ 1 →
          |closedShellTDHFVirtualPopulation (D η t) -
            η ^ 2 * closedShellTDHFVirtualOccupiedWeight (Z t)| ≤ C * |η| ^ 3 := by
  sorry

end Coelestis.Response
