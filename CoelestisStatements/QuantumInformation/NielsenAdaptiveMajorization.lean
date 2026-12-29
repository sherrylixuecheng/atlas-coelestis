import CoelestisStatements.QuantumInformation.LoccTreeMonotone
import ThreeQubitMajorization.Basic

/-!
# Spectral majorization under finite adaptive pure-state LOCC · QI-16

A complete local measurement tree acts on a bipartite coefficient matrix.
Its positive spectral tails, with thresholds scaled by the branch probability,
can only increase on average. If every terminal branch is proportional to a
normalized target, this gives all Schmidt majorization inequalities.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix ThreeQubitMajorization

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- On every branch the terminal coefficient matrix is a scalar multiple of the target. -/
def LOCCTree.allLeavesOnRay : LOCCTree m n → Matrix m n ℂ → Matrix m n ℂ → Prop
  | .leaf, Ψ, Φ => ∃ z : ℂ, Ψ = z • Φ
  | .alice M _ next, Ψ, Φ => ∀ j, (next j).allLeavesOnRay (M j * Ψ) Φ
  | .bob N _ next, Ψ, Φ => ∀ j, (next j).allLeavesOnRay (Ψ * (N j)ᵀ) Φ

/-- Positive spectral tail with threshold scaled by the unnormalized state weight. -/
noncomputable def loccSchmidtTail (t : ℝ) (Ψ : Matrix m n ℂ) : ℝ :=
  posTrace (isHermitian_sub_real_one (isHermitian_conjTranspose_mul_self Ψ)
    (t * (Ψᴴ * Ψ).trace.re))

/-- A finite adaptive LOCC protocol cannot decrease a nonnegative-threshold Schmidt tail
on average. -/
theorem loccSchmidtTail_le_leafSum (t : ℝ) (ht : 0 ≤ t) (T : LOCCTree m n)
    (Ψ : Matrix m n ℂ) : loccSchmidtTail t Ψ ≤ T.leafSum (loccSchmidtTail t) Ψ := by
  sorry

/-- A deterministic finite adaptive pure-state protocol requires spectral majorization,
with source squared Schmidt coefficients majorized by the target's. -/
theorem nielsen_of_adaptive_pure_protocol (T : LOCCTree m n) (Ψ Φ : Matrix m n ℂ)
    (hSource : (Ψᴴ * Ψ).trace.re = 1) (hTarget : (Φᴴ * Φ).trace.re = 1)
    (hLeaves : T.allLeavesOnRay Ψ Φ) :
    Majorizes (isHermitian_conjTranspose_mul_self Ψ) (isHermitian_conjTranspose_mul_self Φ) := by
  sorry

end Coelestis.QuantumInformation
