import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Real.Basic

/-!
# BS-07 · Slater–Koster two-centre integrals in terms of direction cosines (proof)

Proofs of the statements in `CoelestisStatements/SolidElectronic/SlaterKoster.lean`, under the
same names. Catalogue id BS-07. Only Mathlib is used (`Matrix.vecMulVec`, `Matrix.diagonal`,
`Matrix.specialOrthogonalGroup`).

**Proof sketch.** Entrywise, `(d dᵀ)_{ab} = d_a d_b` and `I_{ab} = δ_{ab}`, which gives the general
formula and, at `d = (l, m, n)`, the table entries. For the eigenvector statements,
`(d dᵀ) v = (d · v) d`, which is `d` when `d · d = 1` and `0` when `d · v = 0`. For the rotation,
write the bond-frame matrix as `V_{ppπ} I + (V_{ppσ} − V_{ppπ}) e_z e_zᵀ`; conjugating by `R` gives
`V_{ppπ} R Rᵀ + (V_{ppσ} − V_{ppπ}) (R e_z)(R e_z)ᵀ = V_{ppπ} I + (V_{ppσ} − V_{ppπ}) d dᵀ`, using
`R Rᵀ = I` (orthogonality) and `R e_z = d`; this equals `T`. Independence of `R` follows because
both sides equal `T`. Orthogonality alone is used; `det R = 1` is not needed.

See the statement file for the setting, conventions and what is not covered (notably `d` orbitals).
-/

namespace Coelestis.SolidElectronic

open Matrix

/-- The `p`–`p` two-centre hopping matrix for a bond along the unit vector `d = (l, m, n)`:
`T = V_{ppσ} d dᵀ + V_{ppπ} (I − d dᵀ)`. Rows and columns are indexed by `Fin 3`, with
`0, 1, 2` standing for `p_x, p_y, p_z`. `d dᵀ` projects onto the bond (σ part) and `I − d dᵀ`
onto the plane perpendicular to it (π part). -/
def ppHopping (Vσ Vπ : ℝ) (d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Vσ • vecMulVec d d + Vπ • (1 - vecMulVec d d)

/-- The `p`–`p` hopping matrix in the bond frame (bond along `z`):
`diag(V_{ppπ}, V_{ppπ}, V_{ppσ})` on `(p_x, p_y, p_z)`. -/
def bondFrameHopping (Vσ Vπ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![Vπ, Vπ, Vσ]

/-- The `s`–`p` two-centre coupling vector `V_{spσ} d`: its component `a` is the integral
`E_{s,a}` between the `s` orbital on the first atom and `p_a` on the second, where `d` points from
the first atom to the second. -/
def spHopping (Vspσ : ℝ) (d : Fin 3 → ℝ) : Fin 3 → ℝ := Vspσ • d

/-- General Slater–Koster `p`–`p` entry:
`E_{a,b} = d_a d_b V_{ppσ} + (δ_{ab} − d_a d_b) V_{ppπ}`. -/
theorem ppHopping_apply (Vσ Vπ : ℝ) (d : Fin 3 → ℝ) (a b : Fin 3) :
    ppHopping Vσ Vπ d a b =
      d a * d b * Vσ + ((if a = b then 1 else 0) - d a * d b) * Vπ := by
  simp only [ppHopping, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

/-- `E_{x,x} = l² V_{ppσ} + (1 − l²) V_{ppπ}` for `d = (l, m, n)`. -/
theorem ppHopping_xx (Vσ Vπ l m n : ℝ) :
    ppHopping Vσ Vπ ![l, m, n] 0 0 = l ^ 2 * Vσ + (1 - l ^ 2) * Vπ := by
  rw [ppHopping_apply]; simp; ring

/-- `E_{x,y} = l m (V_{ppσ} − V_{ppπ})` for `d = (l, m, n)`. -/
theorem ppHopping_xy (Vσ Vπ l m n : ℝ) :
    ppHopping Vσ Vπ ![l, m, n] 0 1 = l * m * (Vσ - Vπ) := by
  rw [ppHopping_apply]; simp; ring

/-- `E_{s,x} = l V_{spσ}` for `d = (l, m, n)`. -/
theorem spHopping_x (Vspσ l m n : ℝ) : spHopping Vspσ ![l, m, n] 0 = l * Vspσ := by
  simp [spHopping, mul_comm]

/-- σ along the bond: for a unit bond vector, `T d = V_{ppσ} d`. -/
theorem ppHopping_mulVec_bond (Vσ Vπ : ℝ) (d : Fin 3 → ℝ) (hUnit : d ⬝ᵥ d = 1) :
    ppHopping Vσ Vπ d *ᵥ d = Vσ • d := by
  have h : vecMulVec d d *ᵥ d = d := by rw [vecMulVec_mulVec, hUnit, MulOpposite.op_one, one_smul]
  simp [ppHopping, add_mulVec, smul_mulVec, sub_mulVec, h]

/-- π perpendicular to the bond: `T v = V_{ppπ} v` whenever `v ⊥ d`. -/
theorem ppHopping_mulVec_perp (Vσ Vπ : ℝ) (d v : Fin 3 → ℝ) (hPerp : d ⬝ᵥ v = 0) :
    ppHopping Vσ Vπ d *ᵥ v = Vπ • v := by
  have h : vecMulVec d d *ᵥ v = 0 := by rw [vecMulVec_mulVec, hPerp]; simp
  simp [ppHopping, add_mulVec, smul_mulVec, sub_mulVec, h]

/-- Rotation derivation: for any `R ∈ SO(3)` with `R e_z = d`, rotating the bond-frame matrix
`diag(V_{ppπ}, V_{ppπ}, V_{ppσ})` gives `T`. -/
theorem rotate_bondFrameHopping (Vσ Vπ : ℝ) (d : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hRot : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hBond : R *ᵥ Pi.single 2 1 = d) :
    R * bondFrameHopping Vσ Vπ * Rᵀ = ppHopping Vσ Vπ d := by
  have hD : bondFrameHopping Vσ Vπ =
      Vπ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (Vσ - Vπ) • vecMulVec (Pi.single 2 1) (Pi.single 2 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bondFrameHopping, vecMulVec_apply]
  have hRRt : R * Rᵀ = 1 := by
    have := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hRot).1
    simpa [star_eq_conjTranspose] using this
  have hV : R * vecMulVec (Pi.single 2 1) (Pi.single 2 1) * Rᵀ = vecMulVec d d := by
    rw [mul_vecMulVec, vecMulVec_mul, hBond, ← hBond]
    congr 1
    ext i; simp [vecMul, mulVec, dotProduct, transpose_apply, mul_comm]
  rw [hD, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRRt,
    Matrix.mul_smul, Matrix.smul_mul, hV]
  ext i j
  simp [ppHopping, sub_smul]; ring

/-- The rotated matrix is the same for any two rotations taking `e_z` to `d`. -/
theorem rotate_bondFrameHopping_indep (Vσ Vπ : ℝ) (d : Fin 3 → ℝ)
    (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (hRot₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hRot₂ : R₂ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hBond₁ : R₁ *ᵥ Pi.single 2 1 = d) (hBond₂ : R₂ *ᵥ Pi.single 2 1 = d) :
    R₁ * bondFrameHopping Vσ Vπ * R₁ᵀ = R₂ * bondFrameHopping Vσ Vπ * R₂ᵀ := by
  rw [rotate_bondFrameHopping Vσ Vπ d R₁ hRot₁ hBond₁,
    rotate_bondFrameHopping Vσ Vπ d R₂ hRot₂ hBond₂]

end Coelestis.SolidElectronic
