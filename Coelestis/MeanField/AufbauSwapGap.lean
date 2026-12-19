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
  dsimp only
  rw [mulVec_transpose] at hx hy
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  obtain ⟨h1h, h1P⟩ := proj_sub_rankOne hPh hPP hx0 hx
  have hyx : y ⬝ᵥ star x = 0 := by
    rw [← mulVec_star_eq hPh hx, dotProduct_mulVec, hy, zero_dotProduct]
  have hy' : y ᵥ* (P - rankOne x) = 0 := by
    rw [vecMul_sub, hy, vecMul_rankOne, hyx, mul_zero, zero_smul, sub_zero]
  obtain ⟨hQh, hQQ⟩ := proj_add_rankOne h1h h1P hy0 hy'
  have hQtr : (P - rankOne x + rankOne y).trace = N := by
    rw [trace_add, trace_sub, hPtr, trace_rankOne hx0, trace_rankOne hy0]
    ring
  have hTest := hmin _ hQh hQQ hQtr
  have hSwap : P - rankOne x + rankOne y =
      P + ((1 : ℝ) : ℂ) • (rankOne y - rankOne x) := by simp; abel
  rw [hSwap, hfEnergy_add_smul_fock] at hTest
  simp only [Matrix.sub_apply, mul_sub, sum_sub_distrib, sum_mul_rankOne, hx1, hy1,
    inv_one, one_mul, Complex.sub_re, one_pow, mul_one] at hTest
  linarith

end Coelestis.MeanField
