import Coelestis.Inorganic.OctahedralDSplitting
import Coelestis.Inorganic.OctahedralFTermOrgel

/-!
# Orgel diagrams in an octahedral field: assembly (IC-06)

Theory. Orgel (1955): the energies of the high-spin terms of dⁿ ions as functions of the cubic
ligand-field strength Dq. This module re-exposes, under one module, the results proved in
`Coelestis.Inorganic.OctahedralDSplitting` (one-electron D term, d¹ and d⁹) and
`Coelestis.Inorganic.OctahedralFTermOrgel` (F/P terms of d², d³, d⁷, d⁸; ⁵D of d⁴ and d⁶; ⁶S of
d⁵). Each theorem below is a wrapper with the hypotheses of the original intact.

Setting and inputs (see the two component modules): real d orbitals with the explicit induced C₄
and C₃ action; a one-electron field `H` commuting with both, with `tr H = 0` and
`H 3 3 − H 0 0 = 10 Dq`; free-ion term energies `E_F`, `E_F + 15 B`, `E_D`, `E_S` as parameters;
hole fields `−H`, `pairOp (−H)`, `tripleOp (−H)` for d⁹, d⁸, d⁷; maximal spin only.

Derived: the e_g/t₂g commutant (Schur), the D-term levels 6 Dq and −4 Dq, the d² triplet
weak-field matrix with ³A₂g at E_F + 12 Dq, ³T₂g at E_F + 2 Dq and the ³T₁g secular equation, its
non-crossing roots, the d⁸, d³ and d⁷ diagrams, d⁶ and d⁴ quintets with the d¹ and inverted
patterns, and the unsplit d⁵ sextet.

Not covered: spin states below the maximum (singlets, doublets, low and intermediate spin),
the values of E_F, B from Slater integrals, spin–orbit coupling, lower symmetry, and the sign or
size of Dq in a given geometry.

Catalogue id: IC-06. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

open Matrix

/-- The explicit C₄ and C₃ matrices are the action of the octahedral rotations on the d orbitals. -/
theorem orgel_cubic_action (j : Fin 5) (x y z : ℝ) :
    dOrbital j y (-x) z = ∑ i, c4Matrix i j * dOrbital i x y z ∧
      dOrbital j y z x = ∑ i, c3Matrix i j * dOrbital i x y z :=
  ⟨c4Matrix_induced j x y z, c3Matrix_induced j x y z⟩

/-- Schur's lemma for the cubic field on d orbitals. -/
theorem orgel_cubic_commutant (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H) :
    H = H 3 3 • projEg + H 0 0 • projT2g :=
  commutant_form H hC4 hC3

/-- d¹ (²D): e_g at `6 Dq`, t₂g at `−4 Dq`. -/
theorem orgel_d1_levels (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    H = (6 * Dq) • projEg + (-4 * Dq) • projT2g :=
  octahedral_d_levels H Dq hC4 hC3 hBary hGap

/-- d⁹ (²D, one hole): inverted order. -/
theorem orgel_d9_levels (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) (hDq : 0 < Dq) :
    -H = (-6 * Dq) • projEg + (4 * Dq) • projT2g ∧ (-H) 3 3 < (-H) 0 0 ∧ H 0 0 < H 3 3 :=
  d9_hole_levels H Dq hC4 hC3 hBary hGap hDq

/-- Tetrahedral (S₄, C₃) invariance gives the same two-level form. -/
theorem orgel_tetrahedral_commutant (H : Matrix (Fin 5) (Fin 5) ℝ)
    (hS4 : H * c4Matrixᵀ = c4Matrixᵀ * H) (hC3 : H * c3Matrix = c3Matrix * H) :
    H = H 3 3 • projEg + H 0 0 • projT2g :=
  tetrahedral_commutant_form H hS4 hC3

/-- ³F and ³P: the L² projectors on the d² triplet space have ranks (traces) 7 and 3. -/
theorem orgel_lsq_spectral :
    projF.trace = 7 ∧ projP.trace = 3 ∧ projF + projP = 1 ∧
      projF * projF = projF ∧ projP * projP = projP :=
  projF_projP_spectral

/-- d² (³F + ³P) weak-field matrix. -/
theorem orgel_d2_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    weakFieldBasisInv * d2Hamiltonian H EF B * weakFieldBasis = tsBlock EF B Dq :=
  (d2_weak_field H Dq EF B hC4 hC3 hBary hGap).2

/-- The ³T₁g secular equation. -/
theorem orgel_t1_secular (EF B Dq E : ℝ) :
    ((tsBlock EF B Dq).submatrix ![4, 5] ![4, 5] - E • 1).det =
      (EF - 6 * Dq - E) * (EF + 15 * B - E) - 16 * Dq ^ 2 :=
  t1_secular EF B Dq E

/-- The two ³T₁g levels. -/
theorem orgel_t1_levels (EF B Dq E : ℝ) :
    ((tsBlock EF B Dq).submatrix ![4, 5] ![4, 5] - E • 1).det = 0 ↔
      E = EF + d2TanabeSuganoLower B Dq ∨ E = EF + d2TanabeSuganoUpper B Dq :=
  t1_levels EF B Dq E

/-- Non-crossing of the two ³T₁g levels for `B > 0`. -/
theorem orgel_t1_noncrossing (B Dq : ℝ) (hB : 0 < B) :
    d2TanabeSuganoLower B Dq < d2TanabeSuganoUpper B Dq :=
  t1_noncrossing B Dq hB

/-- d⁸ (two holes): the d² matrix with `−Dq`. -/
theorem orgel_d8_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    weakFieldBasisInv * d8Hamiltonian H EF B * weakFieldBasis = tsBlock EF B (-Dq) :=
  (d8_weak_field H Dq EF B hC4 hC3 hBary hGap).2

/-- d³ (⁴F + ⁴P): the d² matrix with `−Dq`. -/
theorem orgel_d3_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    quartetBasisInv * d3Hamiltonian H EF B * quartetBasis = tsBlock EF B (-Dq) :=
  (d3_weak_field H Dq EF B hC4 hC3 hBary hGap).2

/-- d⁷ (three holes, ⁴F + ⁴P): the d² matrix with `Dq`. -/
theorem orgel_d7_weak_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    quartetBasisInv * d7Hamiltonian H EF B * quartetBasis = tsBlock EF B Dq :=
  (d7_weak_field H Dq EF B hC4 hC3 hBary hGap).2

/-- d⁴ (⁵D): inverted pattern, ⁵E_g at `E_D − 6 Dq`, ⁵T₂g at `E_D + 4 Dq`. -/
theorem orgel_d4_quintet (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq ED : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d4Hamiltonian H ED = (ED - 6 * Dq) • projEg + (ED + 4 * Dq) • projT2g :=
  d4_quintet H Dq ED hC4 hC3 hBary hGap

/-- d⁵ (⁶A₁g): one level, not split. -/
theorem orgel_d5_sextet (H : Matrix (Fin 5) (Fin 5) ℝ) (ES : ℝ) (hBary : H.trace = 0) :
    d5Energy H ES = ES :=
  d5_sextet_unsplit H ES hBary

/-- d⁶ (⁵D): d¹ pattern, ⁵E_g at `E_D + 6 Dq`, ⁵T₂g at `E_D − 4 Dq`. -/
theorem orgel_d6_quintet (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq ED : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    d6Hamiltonian H ED = (ED + 6 * Dq) • projEg + (ED - 4 * Dq) • projT2g :=
  d6_quintet H Dq ED hC4 hC3 hBary hGap

end Coelestis.Inorganic

/-! ## IC-05 · Octahedral d² ³T₁g Tanabe–Sugano block derived from the cubic field (IC-06.x)

Appended 2026-12-25 from the standalone IC-05 draft (import cycle: IC-05's module
`Inorganic.TanabeSugano` is upstream of this one). The IC-05 theorems start from the ³T₁g block
`[[−6 Dq, 4 Dq], [4 Dq, 15 B]]` as a given matrix (`d2TanabeSuganoT1g`). Here the block is derived
from any one-electron operator on the five real d orbitals that commutes with the explicit octahedral
C₄ and C₃ actions, has zero trace and gap `H₃₃ − H₀₀ = 10 Dq`, via `orgel_d2_weak_field` and
`tsBlock_t1`; its secular roots are `E_F` plus the two IC-05 branches. The free-ion energies `E_F`
(³F) and `E_F + 15 B` (³P) are model inputs as in IC-06. Not covered: singlets, other dⁿ, spin–orbit
coupling, the Racah parameter C. Written by Claude Opus 5.5 medium. -/
namespace Coelestis.Inorganic

open Matrix

/-- **IC-05 block from the cubic field.** The ³T₁g block of the d² triplet Hamiltonian in the
weak-field basis is `E_F + ` the Tanabe–Sugano matrix `[[−6 Dq, 4 Dq], [4 Dq, 15 B]]`. -/
theorem tanabeSugano_t1g_block_of_cubic_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    (weakFieldBasisInv * d2Hamiltonian H EF B * weakFieldBasis).submatrix ![4, 5] ![4, 5] =
      EF • 1 + d2TanabeSuganoT1g B Dq := by
  rw [orgel_d2_weak_field H Dq EF B hC4 hC3 hBary hGap]
  exact (tsBlock_t1 EF B Dq).1

/-- **IC-05 branch energies from the cubic field.** The secular roots of the derived ³T₁g block
are `E_F` plus the lower and upper Tanabe–Sugano branch energies. -/
theorem tanabeSugano_t1g_levels_of_cubic_field (H : Matrix (Fin 5) (Fin 5) ℝ) (Dq EF B E : ℝ)
    (hC4 : H * c4Matrix = c4Matrix * H) (hC3 : H * c3Matrix = c3Matrix * H)
    (hBary : H.trace = 0) (hGap : H 3 3 - H 0 0 = 10 * Dq) :
    ((weakFieldBasisInv * d2Hamiltonian H EF B * weakFieldBasis).submatrix ![4, 5] ![4, 5] -
        E • 1).det = 0 ↔
      E = EF + d2TanabeSuganoLower B Dq ∨ E = EF + d2TanabeSuganoUpper B Dq := by
  rw [orgel_d2_weak_field H Dq EF B hC4 hC3 hBary hGap]
  exact orgel_t1_levels EF B Dq E

end Coelestis.Inorganic
