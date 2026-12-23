import CoelestisStatements.ParticlePhysics.SU2SkewBlockReduction
import CoelestisStatements.ParticlePhysics.SU2PfaffianConcatenation
import CoelestisStatements.ParticlePhysics.SU2FourModePfaffian
import CoelestisStatements.ParticlePhysics.SU2CoupledKernel

/-!
# PP-51 · Scope-closed finite skew-block/Pfaffian parity assembly (part of PP-14)

This statement assembles only finite-dimensional real matrix algebra: a skew block
congruence, the four-mode Pfaffian Schur formula, the corresponding kernel
criterion, and a prescribed crossing-factor parity recurrence. It assumes the
regular block is invertible and the local sign factors are supplied. It does not
derive a continuum Dirac reduction, a global SU(2) gauge anomaly, a topological
index, or any gauge-field statement.
-/
set_option autoImplicit false
open Matrix
namespace Coelestis.ParticlePhysics

theorem su2_finite_pfaffian_scope_closed
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : Matrix ι ι ℝ) [Invertible B] (D : Matrix κ κ ℝ)
    (C : Matrix ι κ ℝ) (hB : Bᵀ = -B) (hD : Dᵀ = -D)
    (flags : ℕ → Bool) (orientedSign : ℕ → ℤ)
    (hstep : ∀ k, orientedSign (k + 1) =
      ((-1 : ℤ) ^ (if flags k then 1 else 0 : ℕ)) * orientedSign k)
    (r a b c d s : ℝ) (hr : r ≠ 0) (n : ℕ) (v : Fin 4 → ℝ) :
    (let K := -(⅟ B * C)
     let P := fromBlocks (1 : Matrix ι ι ℝ) K 0 (1 : Matrix κ κ ℝ)
     let Q := D - Cᵀ * K
     P.det = 1 ∧ Pᵀ * fromBlocks B C (-Cᵀ) D * P = fromBlocks B 0 0 Q ∧ Qᵀ = -Q) ∧
    orientedSign n = (-1 : ℤ) ^ (∑ k ∈ Finset.range n, if flags k then 1 else 0 : ℕ) * orientedSign 0 ∧
    su2PfaffianFour (su2FourModeMatrix r a b c d s) =
      r * (s - (a * d - b * c) / r) ∧
    (su2FourModeMatrix r a b c d s *ᵥ v = 0 ↔
      v 0 = (c * v 2 + d * v 3) / r ∧ v 1 = -(a * v 2 + b * v 3) / r ∧
      (s - (a * d - b * c) / r) * v 2 = 0 ∧
      (s - (a * d - b * c) / r) * v 3 = 0) := by
  sorry

end Coelestis.ParticlePhysics
