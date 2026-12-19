import DFT.Lattice.RDMFT.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DF-27 · Gilbert determination of the real nondegenerate ground-state ray

For real fixed-particle-number lattice states with a common interaction,
lean_dft's weak Gilbert theorem transfers ground-state membership when the
one-particle density matrices agree. If the ground-state space of the first
Hamiltonian is one-dimensional, normalization then gives equality up to sign.
No uniqueness of the one-body operator or continuum limit is asserted.
-/
namespace Coelestis.DFT

open DFT.Lattice.Fermions DFT.Lattice.RDMFT QM.Finite QM.ManyBody Matrix

/-- One-dimensional ground-state space plus equal 1-RDM implies equality of the
normalized real many-body states modulo their global sign. -/
theorem gilbert_ground_ray {M N : ℕ}
    {W : Matrix (Conf M N) (Conf M N) ℝ} {h h' : Matrix (Fin M) (Fin M) ℝ}
    {ψ ψ' : Conf M N → ℝ}
    (hψ : IsGroundState (hamR W h) ψ) (hψ' : IsGroundState (hamR W h') ψ')
    (hNorm : ψ ⬝ᵥ ψ = 1) (hNorm' : ψ' ⬝ᵥ ψ' = 1) (hRDM : rdm ψ = rdm ψ')
    (hSimple : ∀ φ, IsGroundState (hamR W h) φ → ∃ a : ℝ, φ = a • ψ) :
    ψ' = ψ ∨ ψ' = -ψ := by
  sorry

end Coelestis.DFT
