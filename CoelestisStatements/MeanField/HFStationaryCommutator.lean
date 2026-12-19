import QM.ManyBody.HartreeFockAufbau
import Mathlib.Tactic.NoncommRing

/-!
# MF-17 · Rotational first variations and the Fock commutator

The trace of Fᵀ against the infinitesimal unitary variation [K,P] is
the linear Hartree–Fock variation at the density projection P. All
real trace variations vanish iff the Fock matrix commutes with Pᵀ.
The reverse argument tests a skew-adjoint generator proportional to
the commutator itself, reducing stationarity to its squared trace norm.
-/
namespace Coelestis.MeanField

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- For Hermitian density and Fock operators, infinitesimal orbital stationarity
is equivalent to the projector commutator equation. -/
theorem hf_rotational_stationarity_iff {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ}
    (hP : P.IsHermitian) (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) :
    let F := fockMat h V P
    (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
      (trace (Fᵀ * (K * P - P * K))).re = 0) ↔ F * Pᵀ = Pᵀ * F := by
  sorry

end Coelestis.MeanField
