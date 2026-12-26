import Coelestis.ChemicalGraph.HuckelHeteroRing
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# CG-18 (extension draft) · The band-edge level of the SSH ring needs an even number of cells

**Theory and setting.** The bond-alternating Hückel (SSH) ring of `2n` sites, `n ≥ 1` cells, real
hoppings `t1` (even bonds) and `t2` (odd bonds), as defined in `HuckelHeteroRing`
(`sshRing`, `sshBondHopping`). For `n = 1` the two bonds join the same pair and add.

**Result.** For `t1 t2 ≠ 0` the value `|t1 − t2|` is a level if and only if `n` is even. For `n` odd
no eigenvalue satisfies `E² = (t1 − t2)²`. The one-cell ring with `t1 = 2`, `t2 = 1` therefore
refutes `sshRing_gap_attained` with `hEven` deleted.

**Proof sketch.** Squaring `H` on one sublattice gives
`t1 t2 (ψ(x+4) + ψ(x)) + (t1² + t2²) ψ(x+2) = E² ψ(x+2)`. At `E² = (t1 − t2)²` this says that
`D(x) = ψ(x) + ψ(x+2)` changes sign under `x ↦ x + 2`. Going `n` steps around the ring gives
`D = (−1)ⁿ D = −D`, so `D = 0`. Then `ψ` changes sign under the same shift and vanishes too.
The converse is `sshRing_gap_attained`.

**Assumption used.** `t1 t2 ≠ 0`: if one hopping vanishes, `|t1 − t2|` is a level for every `n`.

Catalogue id: CG-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Matrix

private lemma val_succ_parity (n : ℕ) [NeZero n] (z : ZMod (2 * n)) :
    (z + 1).val % 2 = 0 ↔ ¬ z.val % 2 = 0 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
  constructor <;> intro h <;> omega

private lemma antiperiodic_eq_zero (n : ℕ) (hOdd : Odd n) (f : ZMod (2 * n) → ℂ)
    (h : ∀ x, f (x + 2) = -f x) (x : ZMod (2 * n)) : f x = 0 := by
  have hIter : ∀ (k : ℕ) (y : ZMod (2 * n)),
      f (y + 2 * (k : ZMod (2 * n))) = (-1) ^ k * f y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      have e : y + 2 * ((k + 1 : ℕ) : ZMod (2 * n)) = (y + 2 * (k : ZMod (2 * n))) + 2 := by
        push_cast; ring
      rw [e, h, ih, pow_succ]
      ring
  have hz : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
    have hSelf := ZMod.natCast_self (2 * n)
    push_cast at hSelf
    exact hSelf
  have hx := hIter n x
  rw [hz, add_zero, hOdd.neg_one_pow] at hx
  linear_combination hx / 2

private lemma forward_equation (n : ℕ) [NeZero n] (t1 t2 E : ℝ) (ψ : ZMod (2 * n) → ℂ)
    (hEigen : sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ) (y : ZMod (2 * n)) :
    ((sshBondHopping n t1 t2 (y + 1) : ℝ) : ℂ) * ψ (y + 2) +
      ((sshBondHopping n t1 t2 y : ℝ) : ℂ) * ψ y = (E : ℂ) * ψ (y + 1) := by
  have h := congrFun hEigen (y + 1)
  rw [sshRing_mulVec, Pi.smul_apply, smul_eq_mul] at h
  have e1 : y + 1 + 1 = y + 2 := by ring
  have e2 : y + 1 - 1 = y := by ring
  rw [e1, e2] at h
  exact h

private lemma band_edge_recurrence (n : ℕ) [NeZero n] (t1 t2 E : ℝ) (hProd : t1 * t2 ≠ 0)
    (hLevel : E ^ 2 = (t1 - t2) ^ 2) (ψ : ZMod (2 * n) → ℂ)
    (hEigen : sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ) (x : ZMod (2 * n)) :
    ψ (x + 4) + 2 * ψ (x + 2) + ψ x = 0 := by
  have h0 := forward_equation n t1 t2 E ψ hEigen x
  have h1 := forward_equation n t1 t2 E ψ hEigen (x + 1)
  have h2 := forward_equation n t1 t2 E ψ hEigen (x + 2)
  have a1 : x + 1 + 1 = x + 2 := by ring
  have a2 : x + 1 + 2 = x + 3 := by ring
  have a3 : x + 2 + 1 = x + 3 := by ring
  have a4 : x + 2 + 2 = x + 4 := by ring
  rw [a1, a2] at h1
  rw [a3, a4] at h2
  have p0 := val_succ_parity n x
  have p1 := val_succ_parity n (x + 1)
  have p2 := val_succ_parity n (x + 2)
  rw [a1] at p1
  rw [a3] at p2
  have hE : (E : ℂ) ^ 2 = ((t1 : ℂ) - t2) ^ 2 := by exact_mod_cast hLevel
  have hP : (t1 : ℂ) * t2 ≠ 0 := by exact_mod_cast hProd
  have key : (t1 : ℂ) * t2 * (ψ (x + 4) + 2 * ψ (x + 2) + ψ x) = 0 := by
    by_cases hx : x.val % 2 = 0
    · have q1 : ¬ (x + 1).val % 2 = 0 := fun h => (p0.mp h) hx
      have q2 : (x + 2).val % 2 = 0 := p1.mpr q1
      have q3 : ¬ (x + 3).val % 2 = 0 := fun h => (p2.mp h) q2
      simp only [sshBondHopping, if_pos hx, if_neg q1, if_pos q2, if_neg q3] at h0 h1 h2
      linear_combination (t1 : ℂ) * h2 + (t2 : ℂ) * h0 + (E : ℂ) * h1 + ψ (x + 2) * hE
    · have q1 : (x + 1).val % 2 = 0 := p0.mpr hx
      have q2 : ¬ (x + 2).val % 2 = 0 := fun h => (p1.mp h) q1
      have q3 : (x + 3).val % 2 = 0 := p2.mpr q2
      simp only [sshBondHopping, if_neg hx, if_pos q1, if_neg q2, if_pos q3] at h0 h1 h2
      linear_combination (t2 : ℂ) * h2 + (t1 : ℂ) * h0 + (E : ℂ) * h1 + ψ (x + 2) * hE
  exact (mul_eq_zero.mp key).resolve_left hP

/-- For an odd number of cells and `t1 t2 ≠ 0`, no eigenvector of the SSH ring has energy
`E` with `E² = (t1 − t2)²`. -/
theorem sshRing_no_band_edge_of_odd (n : ℕ) [NeZero n] (hOdd : Odd n) (t1 t2 E : ℝ)
    (hProd : t1 * t2 ≠ 0) (hLevel : E ^ 2 = (t1 - t2) ^ 2) (ψ : ZMod (2 * n) → ℂ)
    (hEigen : sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ) : ψ = 0 := by
  have hRec := band_edge_recurrence n t1 t2 E hProd hLevel ψ hEigen
  have hD : ∀ x, ψ x + ψ (x + 2) = 0 := by
    refine antiperiodic_eq_zero n hOdd (fun x => ψ x + ψ (x + 2)) ?_
    intro x
    have a4 : x + 2 + 2 = x + 4 := by ring
    simp only [a4]
    linear_combination hRec x
  funext x
  refine antiperiodic_eq_zero n hOdd ψ ?_ x
  intro y
  linear_combination hD y

/-- For `t1 t2 ≠ 0` the band-edge value `|t1 − t2|` is a level of the SSH ring if and only if the
number of cells is even. -/
theorem sshRing_band_edge_iff (n : ℕ) [NeZero n] (t1 t2 : ℝ) (hProd : t1 * t2 ≠ 0) :
    (∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((|t1 - t2| : ℝ) : ℂ) • ψ) ↔
      Even n := by
  constructor
  · rintro ⟨ψ, hNonzero, hEigen⟩
    by_contra hNot
    have hOdd : Odd n := Nat.not_even_iff_odd.mp hNot
    exact hNonzero (sshRing_no_band_edge_of_odd n hOdd t1 t2 (|t1 - t2|) hProd (sq_abs _) ψ hEigen)
  · intro hEven
    exact (sshRing_gap_attained n hEven t1 t2).1

/-- `sshRing_gap_attained` is false without `hEven`: the one-cell ring with `t1 = 2`, `t2 = 1`
does not have the level `|2 − 1|`. -/
theorem sshRing_gap_attained_needs_even :
    ¬ ∀ (n : ℕ) [NeZero n] (t1 t2 : ℝ),
      ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((|t1 - t2| : ℝ) : ℂ) • ψ := by
  intro h
  have hEven : Even 1 := (sshRing_band_edge_iff 1 2 1 (by norm_num)).mp (h 1 2 1)
  exact Nat.not_even_one hEven

end Coelestis.ChemicalGraph
