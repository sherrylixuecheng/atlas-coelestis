import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Basic.Real.Basic

/-!
# BS-07 · Slater–Koster two-centre integrals in terms of direction cosines (statement)

**Theory.** In the two-centre approximation of tight binding, the hopping integral between an
orbital on atom A and an orbital on atom B depends only on the bond vector. In a frame whose `z`
axis lies along the bond the integrals are diagonal in the angular-momentum projection about the
bond: for `p` orbitals, `p_z`–`p_z` gives `V_{ppσ}`, `p_x`–`p_x` and `p_y`–`p_y` give `V_{ppπ}`,
and all mixed ones vanish; for `s`–`p`, only `s`–`p_z` survives and equals `V_{spσ}`. Slater and
Koster (1954) rotated this back to the crystal frame. With the bond along the unit vector
`d = (l, m, n)` (direction cosines), the results are

  `E_{s,x} = l V_{spσ}`,
  `E_{x,x} = l² V_{ppσ} + (1 − l²) V_{ppπ}`,
  `E_{x,y} = l m (V_{ppσ} − V_{ppπ})`,

and in general `E_{a,b} = d_a d_b V_{ppσ} + (δ_{ab} − d_a d_b) V_{ppπ}` for `a, b ∈ {x, y, z}`.

**Setting.** Real `p` orbitals are the basis vectors `e₁, e₂, e₃` of `ℝ³` (indices `0, 1, 2` of
`Fin 3` for `p_x, p_y, p_z`); matrices are `Matrix (Fin 3) (Fin 3) ℝ`. The coordinate-free form of
the rotation argument is the operator `T = V_{ppσ} d dᵀ + V_{ppπ} (I − d dᵀ)` (`ppHopping`): σ along
the bond, π in the perpendicular plane. The statements are:

* the general matrix-element formula for `T` (no hypothesis on `d`) and the three table entries;
* for a unit vector `d`, `T d = V_{ppσ} d`, and `T v = V_{ppπ} v` for every `v ⊥ d`;
* the rotation derivation: for any `R ∈ SO(3)` taking the bond-frame `z` axis to `d`
  (`R e_z = d`), `R · diag(V_{ppπ}, V_{ppπ}, V_{ppσ}) · Rᵀ = T`; hence the rotated matrix does not
  depend on which such `R` is used (the residual rotation about the bond is irrelevant);
* the `s`–`p` entry: the coupling vector `V_{spσ} d` has `x` component `l V_{spσ}`.

The sign convention is that `d` points from the atom carrying the first orbital to the atom
carrying the second; reversing the bond (`d ↦ −d`) leaves the `p`–`p` block unchanged and flips the
sign of the `s`–`p` entries. The integrals `V_{spσ}, V_{ppσ}, V_{ppπ}` are arbitrary real
parameters.

**Not covered here.** `d` orbitals (and `s`–`d`, `p`–`d`, `d`–`d` entries of the Slater–Koster
table), the existence of a rotation `R ∈ SO(3)` with `R e_z = d` for every unit `d` (we only use
that one is given), the derivation of the bond-frame diagonal form from the axial symmetry of the
two-centre potential, three-centre integrals, non-orthogonal (overlap) corrections, and the
assembly of these integrals into the Bloch Hamiltonian `H(k) = Σ_R e^{ik·R} E(R)` (SS-04).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidElectronic/SlaterKoster.lean` under the same names.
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
  sorry

/-- `E_{x,x} = l² V_{ppσ} + (1 − l²) V_{ppπ}` for `d = (l, m, n)`. -/
theorem ppHopping_xx (Vσ Vπ l m n : ℝ) :
    ppHopping Vσ Vπ ![l, m, n] 0 0 = l ^ 2 * Vσ + (1 - l ^ 2) * Vπ := by
  sorry

/-- `E_{x,y} = l m (V_{ppσ} − V_{ppπ})` for `d = (l, m, n)`. -/
theorem ppHopping_xy (Vσ Vπ l m n : ℝ) :
    ppHopping Vσ Vπ ![l, m, n] 0 1 = l * m * (Vσ - Vπ) := by
  sorry

/-- `E_{s,x} = l V_{spσ}` for `d = (l, m, n)`. -/
theorem spHopping_x (Vspσ l m n : ℝ) : spHopping Vspσ ![l, m, n] 0 = l * Vspσ := by
  sorry

/-- σ along the bond: for a unit bond vector, `T d = V_{ppσ} d`. -/
theorem ppHopping_mulVec_bond (Vσ Vπ : ℝ) (d : Fin 3 → ℝ) (hUnit : d ⬝ᵥ d = 1) :
    ppHopping Vσ Vπ d *ᵥ d = Vσ • d := by
  sorry

/-- π perpendicular to the bond: `T v = V_{ppπ} v` whenever `v ⊥ d`. -/
theorem ppHopping_mulVec_perp (Vσ Vπ : ℝ) (d v : Fin 3 → ℝ) (hPerp : d ⬝ᵥ v = 0) :
    ppHopping Vσ Vπ d *ᵥ v = Vπ • v := by
  sorry

/-- Rotation derivation: for any `R ∈ SO(3)` with `R e_z = d`, rotating the bond-frame matrix
`diag(V_{ppπ}, V_{ppπ}, V_{ppσ})` gives `T`. -/
theorem rotate_bondFrameHopping (Vσ Vπ : ℝ) (d : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hRot : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hBond : R *ᵥ Pi.single 2 1 = d) :
    R * bondFrameHopping Vσ Vπ * Rᵀ = ppHopping Vσ Vπ d := by
  sorry

/-- The rotated matrix is the same for any two rotations taking `e_z` to `d`. -/
theorem rotate_bondFrameHopping_indep (Vσ Vπ : ℝ) (d : Fin 3 → ℝ)
    (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ)
    (hRot₁ : R₁ ∈ specialOrthogonalGroup (Fin 3) ℝ) (hRot₂ : R₂ ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hBond₁ : R₁ *ᵥ Pi.single 2 1 = d) (hBond₂ : R₂ *ᵥ Pi.single 2 1 = d) :
    R₁ * bondFrameHopping Vσ Vπ * R₁ᵀ = R₂ * bondFrameHopping Vσ Vπ * R₂ᵀ := by
  sorry

end Coelestis.SolidElectronic
