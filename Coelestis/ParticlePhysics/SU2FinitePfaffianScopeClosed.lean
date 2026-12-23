import Coelestis.ParticlePhysics.SU2SkewBlockReduction
import Coelestis.ParticlePhysics.SU2PfaffianConcatenation
import Coelestis.ParticlePhysics.SU2FourModePfaffian
import Coelestis.ParticlePhysics.SU2CoupledKernel

/-! PP-51 · Finite matrix/Pfaffian assembly for PP-14.1. Continuum and topological claims are excluded. -/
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
    su2PfaffianFour (su2FourModeMatrix r a b c d s) = r * (s - (a * d - b * c) / r) ∧
    (su2FourModeMatrix r a b c d s *ᵥ v = 0 ↔
      v 0 = (c * v 2 + d * v 3) / r ∧ v 1 = -(a * v 2 + b * v 3) / r ∧
      (s - (a * d - b * c) / r) * v 2 = 0 ∧
      (s - (a * d - b * c) / r) * v 3 = 0) := by
  dsimp
  exact ⟨su2_skew_block_congruence B D C hB hD,
    su2_pfaffian_crossing_parity flags orientedSign hstep n,
    su2_four_mode_pfaffian_schur r a b c d s hr,
    su2_coupled_kernel_iff r a b c d s hr v⟩

end Coelestis.ParticlePhysics
