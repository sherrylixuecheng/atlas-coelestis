import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Finite-dimensional ideal-MHD energy criterion (PL-28)

Use a finite mass-normalized second-order model q̈ = −Aq with a real Hermitian
stiffness matrix A. A normal mode exp(γ t) v with γ real and strictly positive
obeys A v = −γ² v. Positivity of the stiffness quadratic form excludes these
modes. Conversely a negative spectral value supplies a mode and the rate
sqrt(−λ). The stiffness and mass normalization are inputs. Zero eigenvalues
can give neutral or secular motion, and no continuum or nonlinear stability
claim is made.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Matrix WithLp

/-- A finite Hermitian stiffness is semidefinite iff no real exponential mode grows. -/
theorem finiteMHDEnergy_iff_no_growing_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hHerm : A.IsHermitian) :
    A.PosSemidef ↔ ¬ ∃ (γ : ℝ) (v : ι → ℝ), 0 < γ ∧ v ≠ 0 ∧
      A *ᵥ v = (-(γ ^ 2) : ℝ) • v := by
  constructor
  · rintro hPSD ⟨γ, v, hγ, hv, hMode⟩
    have hQuadratic := hPSD.dotProduct_mulVec_nonneg v
    rw [hMode, dotProduct_smul, smul_eq_mul] at hQuadratic
    exact (not_lt_of_ge hQuadratic) (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (sq_pos_of_pos hγ)) (dotProduct_star_self_pos_iff.mpr hv))
  · intro hNoMode
    apply hHerm.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    by_contra! hNeg
    have hPositive : 0 < -hHerm.eigenvalues i := neg_pos.mpr hNeg
    have hRate : -(Real.sqrt (-hHerm.eigenvalues i) ^ 2) = hHerm.eigenvalues i := by
      rw [Real.sq_sqrt hPositive.le, neg_neg]
    apply hNoMode
    refine ⟨Real.sqrt (-hHerm.eigenvalues i), ⇑(hHerm.eigenvectorBasis i),
      Real.sqrt_pos.2 hPositive, ?_, ?_⟩
    · exact (ofLp_eq_zero 2).ne.mpr (hHerm.eigenvectorBasis.orthonormal.ne_zero i)
    · rw [hRate]
      exact hHerm.mulVec_eigenvectorBasis i

end Coelestis.Plasma
