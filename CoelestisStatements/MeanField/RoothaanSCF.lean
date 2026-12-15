import QM.ManyBody.SCF.OptimalDamping
import Mathlib.Data.Fin.VecNotation

/-!
# MF-12 · A two-mode Roothaan cycle

Take two orthonormal modes, one fermion, a zero one-body matrix and
an attractive diagonal interaction of strength one on pairs of distinct modes.
A Roothaan step occupies a rank-one projector minimizing the linear Fock
energy at the current density. The orthogonal coordinate projectors form
a two-cycle: each one's Fock matrix has the other as its lowest
orbital, with gap one. This finite model makes the nonconvergence explicit.
-/

namespace Coelestis.MeanField

open Matrix Set Filter QM.ManyBody
open scoped Topology ComplexOrder

set_option autoImplicit false

local notation "Orb" => Fin 2
local notation "Density" => Matrix Orb Orb ℂ

/-- Coordinate projectors in the two-mode model. -/
def roothaanCoordinate (i : Orb) : Density :=
  Matrix.diagonal (fun j => if i = j then 1 else 0)

/-- A Hermitian, exchange-symmetric interaction in the product basis. -/
def roothaanAttraction : Matrix (Orb × Orb) (Orb × Orb) ℂ :=
  Matrix.diagonal (fun i => if i.1 ≠ i.2 then -1 else 0)

/-- Each Fock pairing is minus the population in the other orbital. -/
theorem roothaan_two_mode_pairings (Q : Density) :
    fockPairing 0 roothaanAttraction (roothaanCoordinate 0) Q = -(Q 1 1).re ∧
    fockPairing 0 roothaanAttraction (roothaanCoordinate 1) Q = -(Q 0 0).re := by
  sorry

/-- Pure Roothaan iteration can alternate between distinct admissible projectors. -/
theorem roothaan_two_cycle :
    ∃ D : ℕ → Density, D 0 ≠ D 1 ∧ (∀ k, D (k + 2) = D k) ∧
      (¬ ∃ A, Tendsto D atTop (𝓝 A)) ∧
      ∀ k, D k ∈ hfDensitySet 2 1 ∧ D k * D k = D k ∧
        IsMinOn (fockPairing 0 roothaanAttraction (D k)) (hfDensitySet 2 1) (D (k + 1)) := by
  sorry

end Coelestis.MeanField
