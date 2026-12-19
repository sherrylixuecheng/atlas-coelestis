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
  sorry

end Coelestis.Plasma
