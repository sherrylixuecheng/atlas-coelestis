import Coelestis.Relativistic.DiracSpectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# RQ-07 · Frequency-independent Breit interaction at fixed separation

At a fixed nonzero electron separation vector `d`, write `r = ‖d‖` and `n = d/r`.
On the product of the two Dirac spinor spaces, write `G = ∑ᵢ αᵢ ⊗ αᵢ` and
`N = (α·n) ⊗ (α·n)`. In atomic units the frequency-independent Breit matrix is
`−(G + N)/(2r)`, with Gaunt matrix `−G/r` and static retardation matrix `(G − N)/(2r)`.
These coefficients are the physical input from the static Coulomb-gauge formula. The matrix is
Hermitian, splits into the Gaunt and retardation terms, and is invariant under simultaneous
reversal of the separation and exchange of the two spinor factors.

The proofs use the Hermiticity of the Dirac α matrices, the adjoint and entry formulas for
Kronecker products, and scalar algebra. The result concerns the 16 × 16 spinor matrix at a
single separation, with no continuum operator domain, no-pair projection, frequency limit
from QED, or nonrelativistic reduction.
-/

namespace Coelestis.Relativistic

open Matrix
open scoped Kronecker

local notation "TwoSpinorMatrix" => Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

/-- The direction-independent spinor factor `Σᵢ αᵢ ⊗ αᵢ`. -/
noncomputable def breitGauntFactor : TwoSpinorMatrix :=
  ∑ i, diracAlpha i ⊗ₖ diracAlpha i

/-- Contraction of the Dirac α matrices with the unit separation vector. -/
noncomputable def breitDirection
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ i, ((d.val i / ‖d.val‖ : ℝ) : ℂ) • diracAlpha i

/-- The Gaunt coupling `−(α₁·α₂)/r`. -/
noncomputable def gauntInteraction
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : TwoSpinorMatrix :=
  ((-‖d.val‖⁻¹ : ℝ) : ℂ) • breitGauntFactor

/-- The static retardation correction `(α₁·α₂ − (α₁·n)(α₂·n))/(2r)`. -/
noncomputable def staticBreitRetardation
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : TwoSpinorMatrix :=
  (((2 * ‖d.val‖)⁻¹ : ℝ) : ℂ) • (breitGauntFactor - (breitDirection d ⊗ₖ breitDirection d))

/-- The frequency-independent Breit matrix `−(α₁·α₂ + (α₁·n)(α₂·n))/(2r)`. -/
noncomputable def staticBreitInteraction
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) : TwoSpinorMatrix :=
  ((-(2 * ‖d.val‖)⁻¹ : ℝ) : ℂ) • (breitGauntFactor + (breitDirection d ⊗ₖ breitDirection d))

private theorem breitAlpha_isHermitian (i : Fin 3) : (diracAlpha i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [diracAlpha]

/-- The static Breit interaction is the Gaunt coupling plus the static retardation term. -/
theorem staticBreitInteraction_eq_gaunt_add_retardation
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    staticBreitInteraction d = gauntInteraction d + staticBreitRetardation d := by
  have hr : ‖d.val‖ ≠ 0 := norm_ne_zero_iff.mpr d.property
  ext a b
  simp only [staticBreitInteraction, gauntInteraction, staticBreitRetardation,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hrC : (‖d.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp
  ring

/-- The static Breit matrix is Hermitian. -/
theorem staticBreitInteraction_isHermitian
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    (staticBreitInteraction d).IsHermitian := by
  simp only [Matrix.IsHermitian, staticBreitInteraction, breitGauntFactor, breitDirection,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker,
    (breitAlpha_isHermitian _).eq]

private theorem breitDirection_neg (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    breitDirection ⟨-d.val, neg_ne_zero.mpr d.property⟩ = -breitDirection d := by
  simp [breitDirection, neg_div, Finset.sum_neg_distrib]

/-- Exchanging the electron labels swaps both spinor factors and sends `d` to `−d`. -/
theorem staticBreitInteraction_exchange
    (d : {d : EuclideanSpace ℝ (Fin 3) // d ≠ 0}) :
    (staticBreitInteraction ⟨-d.val, neg_ne_zero.mpr d.property⟩).submatrix
      Prod.swap Prod.swap = staticBreitInteraction d := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.submatrix_apply, staticBreitInteraction, breitDirection_neg, norm_neg,
    Matrix.smul_apply, Matrix.add_apply, Prod.swap_prod_mk, breitGauntFactor, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.neg_apply, neg_mul_neg]
  rw [mul_comm (breitDirection d a₂ b₂)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Coelestis.Relativistic
