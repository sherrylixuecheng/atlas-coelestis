import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# The octahedral d² Tanabe–Sugano triplet spectrum (IC-05)

Use the spin–orbit-free cubic-field model of Tanabe and Sugano (1954, Part I,
doi:10.1143/JPSJ.9.753), retaining the S = 1 sector. Fix B > 0 and
q = Dq > 0, with the one-electron splitting 10q. Energies are relative
to the free-ion `³F` term, so the unperturbed `³P` energy is `15 * B`
as in IC-02. The two `³T₁g` components of `³F` and `³P` have a common
symmetry and form a real symmetric block, given here in the free-ion
basis with the off-diagonal sign fixed by a choice of basis phase.
The isolated `³T₂g` and `³A₂g` components of `³F` have energies
`2 * q` and `12 * q`. These angular matrix elements are inputs to the
model; the proof factors the secular determinant and compares the roots.

The resulting three spin-conserving energy differences start at the
lowest triplet. The singlet sector, proof of the angular matrix elements,
transition intensities and configurations other than d² are outside scope.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- The triplet T₁g term block in the (³F, ³P) parent basis. -/
def d2TanabeSuganoT1g (B q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-6 * q, 4 * q; 4 * q, 15 * B]

/-- The separation of the two mixed T₁g levels. -/
noncomputable def d2TanabeSuganoGap (B q : ℝ) : ℝ :=
  Real.sqrt ((15 * B + 6 * q) ^ 2 + 64 * q ^ 2)

/-- The T₁g branch connected to ³F as the field is switched off. -/
noncomputable def d2TanabeSuganoLower (B q : ℝ) : ℝ :=
  (15 * B - 6 * q - d2TanabeSuganoGap B q) / 2

/-- The T₁g branch connected to ³P as the field is switched off. -/
noncomputable def d2TanabeSuganoUpper (B q : ℝ) : ℝ :=
  (15 * B - 6 * q + d2TanabeSuganoGap B q) / 2

/-- **IC-05.1.** The cubic-field block has exactly the two stated secular roots. -/
theorem d2_tanabe_sugano_t1g_spectrum (B q E : ℝ) :
    (d2TanabeSuganoT1g B q - E • 1).det = 0 ↔
      E = d2TanabeSuganoLower B q ∨ E = d2TanabeSuganoUpper B q := by
  have hSq :
      d2TanabeSuganoGap B q ^ 2 = (15 * B + 6 * q) ^ 2 + 64 * q ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hFactor :
      (d2TanabeSuganoT1g B q - E • 1).det =
        (E - d2TanabeSuganoLower B q) * (E - d2TanabeSuganoUpper B q) := by
    norm_num [d2TanabeSuganoT1g, Matrix.det_fin_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, d2TanabeSuganoLower, d2TanabeSuganoUpper]
    linarith only [hSq]
  rw [hFactor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **IC-05.2.** At positive field the coupled branches move past their uncoupled
diagonals; the lower branch lies strictly below the two isolated triplet terms. -/
theorem d2_tanabe_sugano_triplet_order (B q : ℝ) (hB : 0 < B) (hq : 0 < q) :
    d2TanabeSuganoLower B q < -6 * q ∧ 15 * B < d2TanabeSuganoUpper B q ∧
      d2TanabeSuganoLower B q < 2 * q ∧ 2 * q < 12 * q := by
  have hDiag : 0 ≤ 15 * B + 6 * q := by linarith
  have hGap : 15 * B + 6 * q < d2TanabeSuganoGap B q := by
    rw [d2TanabeSuganoGap, Real.lt_sqrt hDiag]
    linarith [sq_pos_of_pos hq]
  unfold d2TanabeSuganoLower d2TanabeSuganoUpper
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **IC-05.3.** From the lowest triplet, the three transition energies in
units of B are functions of the single horizontal coordinate Dq/B. -/
theorem d2_tanabe_sugano_transition_curves (B q : ℝ) (hB : 0 < B) :
    let x := q / B
    let s := Real.sqrt (225 + 180 * x + 100 * x ^ 2)
    let E₀ := d2TanabeSuganoLower B q
    (2 * q - E₀) / B = 5 * x - 15 / 2 + s / 2 ∧
      (12 * q - E₀) / B = 15 * x - 15 / 2 + s / 2 ∧
      (d2TanabeSuganoUpper B q - E₀) / B = s := by
  dsimp
  have hScale :
      (15 * B + 6 * q) ^ 2 + 64 * q ^ 2 =
        B ^ 2 * (225 + 180 * (q / B) + 100 * (q / B) ^ 2) := by
    field_simp
    ring
  have hGap :
      d2TanabeSuganoGap B q = B * Real.sqrt (225 + 180 * (q / B) + 100 * (q / B) ^ 2) := by
    rw [d2TanabeSuganoGap, hScale, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]
  unfold d2TanabeSuganoLower d2TanabeSuganoUpper
  rw [hGap]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  · field_simp
    ring

end Coelestis.Inorganic
