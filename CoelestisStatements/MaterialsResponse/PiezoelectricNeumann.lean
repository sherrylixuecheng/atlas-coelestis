import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.NatCard
import Mathlib.Tactic

/-!
# Neumann's principle for the piezoelectric tensor

The direct piezoelectric effect relates the polarization `P_i` to the stress `σ_jk` by a
third-rank Cartesian tensor, `P_i = Σ d_ijk σ_jk`. Neumann's principle requires every
point-group operation of the crystal to leave this tensor unchanged.

Setting and assumptions: the tensor is a real array `d : Fin 3 → Fin 3 → Fin 3 → ℝ`. A
coordinate transformation `R` acts on it as a polar (true) tensor,
`d′_ijk = Σ_lmn R_il R_jm R_kn d_lmn`. This is the rank-3 analogue of `rotateStiffness` in
`Coelestis.Elasticity.CubicSymmetry` (EA-02). Invariance under a symmetry operation is the
explicit hypothesis `rotateRank3 R d = d`. Strain symmetry `d_ijk = d_ikj` comes from the
symmetry of the stress tensor and is likewise an explicit hypothesis.

Results:
* the inversion `R = −1` sends `d` to `−d`, so an inversion-invariant polar rank-3 tensor
  vanishes;
* if a set of symmetry operations (for example a centrosymmetric point group) contains the
  inversion, every polar rank-3 tensor invariant under all of them vanishes;
* strain symmetry holds exactly when `d` descends uniquely to coefficients indexed by
  `Fin 3 × Sym2 (Fin 3)`, which has 18 elements. This is the pattern of EA-33.

Proof sketch: each factor `(−1)_il` is `−δ_il`, so the triple sum collapses to `(−1)³ d`.
Then `d = −d` forces `d = 0` componentwise. The descent uses `Sym2.lift` on the last two
indices, and the count is `3 · C(4, 2) = 18`.

Not covered: axial (pseudo) tensors, which carry an extra factor `det R` and are not
annihilated by the inversion, so the vanishing statements say nothing about them; the
reduction of `d` for the noncentrosymmetric point groups; Voigt matrix notation and its
factor-2 conventions; the converse piezoelectric effect and thermodynamic equality of the
direct and converse coefficients; orthogonality of the operations, which the proofs do not
need. Sources to be checked: Nye, *Physical Properties of Crystals*, chapter on third-rank
tensors; Neumann's principle as stated by Voigt.

Catalogue id: MR-45 (extension of EA-02). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Sym2

/-- A real third-rank Cartesian tensor in three dimensions, such as the piezoelectric `d_ijk`. -/
abbrev Rank3Tensor := Fin 3 → Fin 3 → Fin 3 → ℝ

/-- Transformation law of a polar third-rank tensor: `d′_abc = Σ_ijk R_ai R_bj R_ck d_ijk`. -/
def rotateRank3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (d : Rank3Tensor) : Rank3Tensor :=
  fun a b c => ∑ i, ∑ j, ∑ k, Q a i * Q b j * Q c k * d i j k

/-- The inversion `R = −1` acts on a polar third-rank tensor as multiplication by `(−1)³ = −1`. -/
theorem rotateRank3_neg_one (d : Rank3Tensor) : rotateRank3 (-1) d = -d := by
  sorry

/-- Neumann's principle with the inversion: a polar third-rank tensor invariant under
`R = −1` vanishes. -/
theorem polar_rank3_eq_zero_of_inversion (d : Rank3Tensor)
    (hInversion : rotateRank3 (-1) d = d) : d = 0 := by
  sorry

/-- Group form: if the symmetry operations contain the inversion, every polar third-rank
tensor invariant under all of them vanishes. Centrosymmetric crystals are not piezoelectric. -/
theorem invariant_rank3_eq_zero_of_inversion_mem (G : Set (Matrix (Fin 3) (Fin 3) ℝ))
    (hInversionMem : (-1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ G) (d : Rank3Tensor)
    (hInvariant : ∀ Q ∈ G, rotateRank3 Q d = d) : d = 0 := by
  sorry

/-- The coefficient index obtained by forgetting the order of the two stress indices. -/
def piezoComponentIndex (i j k : Fin 3) : Fin 3 × Sym2 (Fin 3) :=
  (i, s(j, k))

/-- Strain symmetry of the last two indices is exactly unique descent to
`Fin 3 × Sym2 (Fin 3)`. -/
theorem piezo_strain_symmetry_iff_unique_coefficients (d : Rank3Tensor) :
    (∀ i j k, d i j k = d i k j) ↔
      ∃! a : Fin 3 × Sym2 (Fin 3) → ℝ,
        ∀ i j k, d i j k = a (piezoComponentIndex i j k) := by
  sorry

/-- A strain-symmetric piezoelectric tensor has 18 independent coefficient slots. -/
theorem piezo_component_count : Nat.card (Fin 3 × Sym2 (Fin 3)) = 18 := by
  sorry

end Coelestis.MaterialsResponse
