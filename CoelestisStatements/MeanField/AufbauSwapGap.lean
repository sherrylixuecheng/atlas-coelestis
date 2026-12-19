import QM.ManyBody.HartreeFockAufbau
import Mathlib.Tactic.Linarith

/-!
# MF-16 · Occupied–virtual gap from an exact determinant swap

A global projection minimizer also minimizes against every determinant
obtained by replacing a normalized occupied orbital by a normalized
virtual orbital. The exact quadratic energy expansion forces the
one-body Fock gap to dominate the negative quadratic interaction of
the swap. A strictly negative swap interaction therefore gives a
strict gap. No strictness for merely semidefinite interactions is used.
-/
namespace Coelestis.MeanField

open Matrix QM.ManyBody Finset

/-- Quantitative Aufbau gap bound, with strictness if the exchange-corrected
quadratic term of the determinant swap is strictly negative. -/
theorem hf_swap_gap {M N : ℕ} {h P : Matrix (Fin M) (Fin M) ℂ}
    {V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hPh : Pᴴ = P) (hPP : P * P = P) (hPtr : P.trace = N)
    (hmin : ∀ Q : Matrix (Fin M) (Fin M) ℂ, Qᴴ = Q → Q * Q = Q → Q.trace = N →
      hfEnergy h V P ≤ hfEnergy h V Q)
    {x y : Fin M → ℂ} (hx : Pᵀ *ᵥ x = x) (hy : Pᵀ *ᵥ y = 0)
    (hx1 : star x ⬝ᵥ x = 1) (hy1 : star y ⬝ᵥ y = 1) :
    let Δ := rankOne y - rankOne x
    let F := fockMat h V P
    0 - (pairForm V Δ Δ).re ≤ (star y ⬝ᵥ (F *ᵥ y)).re - (star x ⬝ᵥ (F *ᵥ x)).re := by
  sorry

end Coelestis.MeanField
