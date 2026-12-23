import Coelestis.SolidElectronic.SlaterKoster

/-!
# Tests for BS-07 · Slater–Koster two-centre integrals in terms of direction cosines

1. **The hypotheses can hold together**: the identity rotation lies in `SO(3)` and takes `e_z` to
   the bond `d = e_z`, so the rotation theorem applies; a cyclic permutation matrix in `SO(3)` takes
   `e_z` to `e_x`. The unit and perpendicularity hypotheses hold for `d = (3/5, 4/5, 0)` and
   `v = (−4/5, 3/5, 0)`.
2. **Known answer**: a bond along `z` gives the bond-frame matrix `diag(V_π, V_π, V_σ)`.
3. **Known answer**: a bond along `x` (`l = 1`) gives `E_{x,x} = V_σ`, `E_{y,y} = V_π`,
   `E_{s,x} = V_{spσ}`, and the rotated bond-frame matrix has `x x` entry `V_σ`.
4. **Known answer**: `d = (3/5, 4/5, 0)` gives `E_{x,x} = (9/25) V_σ + (16/25) V_π` and
   `E_{x,y} = (12/25)(V_σ − V_π)`, `E_{x,z} = 0`.
-/

namespace Coelestis.SolidElectronic.Test

open Coelestis.SolidElectronic Matrix

private theorem one_mem_SO3 : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ specialOrthogonalGroup (Fin 3) ℝ :=
  one_mem _

/-- Test 1 and 2: identity rotation, bond along `z`; the rotated matrix is the bond-frame one. -/
example (Vσ Vπ : ℝ) : ppHopping Vσ Vπ (Pi.single 2 1) = bondFrameHopping Vσ Vπ := by
  rw [← rotate_bondFrameHopping Vσ Vπ _ 1 one_mem_SO3 (Matrix.one_mulVec _)]; simp

/-- The cyclic permutation `e_x ↦ e_y ↦ e_z ↦ e_x`, as a matrix. -/
private def cyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

private theorem cyc_mem_SO3 : cyc ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [cyc, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [cyc, det_fin_three]

private theorem cyc_ez : cyc *ᵥ Pi.single 2 1 = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [cyc, mulVec, dotProduct, Fin.sum_univ_three]

/-- Test 1 and 3: a rotation taking `e_z` to `e_x` exists, and the rotated bond-frame matrix has
`x x` entry `V_σ` (σ bond along `x`). -/
example (Vσ Vπ : ℝ) : (cyc * bondFrameHopping Vσ Vπ * cycᵀ) 0 0 = Vσ := by
  rw [rotate_bondFrameHopping Vσ Vπ _ cyc cyc_mem_SO3 cyc_ez, ppHopping_xx]; ring

/-- Test 3: bond along `x`. -/
example (Vσ Vπ Vspσ : ℝ) : ppHopping Vσ Vπ ![1, 0, 0] 0 0 = Vσ ∧
    ppHopping Vσ Vπ ![1, 0, 0] 1 1 = Vπ ∧ spHopping Vspσ ![1, 0, 0] 0 = Vspσ := by
  refine ⟨by rw [ppHopping_xx]; ring, by rw [ppHopping_apply]; simp, by rw [spHopping_x]; ring⟩

/-- Test 4: `d = (3/5, 4/5, 0)`. -/
example (Vσ Vπ : ℝ) :
    ppHopping Vσ Vπ ![3/5, 4/5, 0] 0 0 = 9/25 * Vσ + 16/25 * Vπ ∧
    ppHopping Vσ Vπ ![3/5, 4/5, 0] 0 1 = 12/25 * (Vσ - Vπ) ∧
    ppHopping Vσ Vπ ![3/5, 4/5, 0] 0 2 = 0 := by
  refine ⟨by rw [ppHopping_xx]; ring, by rw [ppHopping_xy]; ring, by rw [ppHopping_apply]; simp⟩

/-- Test 1: the unit and perpendicularity hypotheses hold together, giving σ and π eigenvectors. -/
example (Vσ Vπ : ℝ) :
    ppHopping Vσ Vπ ![3/5, 4/5, 0] *ᵥ ![3/5, 4/5, 0] = Vσ • ![3/5, 4/5, 0] ∧
    ppHopping Vσ Vπ ![3/5, 4/5, 0] *ᵥ ![-4/5, 3/5, 0] = Vπ • ![-4/5, 3/5, 0] :=
  ⟨ppHopping_mulVec_bond _ _ _ (by simp [dotProduct, Fin.sum_univ_three]; norm_num),
    ppHopping_mulVec_perp _ _ _ _ (by simp [dotProduct, Fin.sum_univ_three]; norm_num)⟩

end Coelestis.SolidElectronic.Test
