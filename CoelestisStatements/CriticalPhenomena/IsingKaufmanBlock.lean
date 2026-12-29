import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import CoelestisStatements.CriticalPhenomena.KramersWannier
import CoelestisStatements.CriticalPhenomena.OnsagerIsingLimit

/-!
# CP-05 · Fourier block of the isotropic Kaufman transfer rotation

At positive coupling K and phase 2πt, the two components of a Fourier
mode carry the onsite dual boost and the phased nearest-neighbour boost.
The product combines the two onsite half steps of Kastening's symmetric
form cyclically. Its determinant and trace give the two exponential roots.
The result includes the half-integer momenta of the even spin-flip sector.
It concerns the vector representation, without a spinor lift or a
claim about multiplicities of the spin transfer eigenvalues.

See Kastening, arXiv:cond-mat/0111380v2, p. 3, equations (32)–(37),
and arXiv:cond-mat/0104398v6, p. 6, equations (88)–(93).
-/

set_option autoImplicit false
open Matrix Polynomial
namespace Coelestis.CriticalPhenomena

/-- Onsite rotation in the order of the two components of a cell. -/
noncomputable def isingKaufmanOnsite (K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cosh (2 * dualCoupling K)), Complex.I * ↑(Real.sinh (2 * dualCoupling K));
    -Complex.I * ↑(Real.sinh (2 * dualCoupling K)), ↑(Real.cosh (2 * dualCoupling K))]

/-- Bond rotation, with forward and backward cyclic shifts in Fourier coordinates. -/
noncomputable def isingKaufmanBond (K t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(Real.cosh (2 * K)),
      -Complex.I * ↑(Real.sinh (2 * K)) * Complex.exp (↑(-(2 * Real.pi * t)) * Complex.I);
    Complex.I * ↑(Real.sinh (2 * K)) * Complex.exp (↑(2 * Real.pi * t) * Complex.I),
      ↑(Real.cosh (2 * K))]

noncomputable def isingKaufmanBlock (K t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  isingKaufmanOnsite K * isingKaufmanBond K t

theorem ising_kaufman_block_det (K t : ℝ) :
    (isingKaufmanBlock K t).det = 1 := by
  sorry

theorem ising_kaufman_block_trace (K t : ℝ) (hK : 0 < K) :
    (isingKaufmanBlock K t).trace = 2 * ↑(Real.cosh (onsagerDispersion K t)) := by
  sorry

theorem ising_kaufman_block_charpoly (K t : ℝ) (hK : 0 < K) :
    (isingKaufmanBlock K t).charpoly =
      (X - C (Real.exp (onsagerDispersion K t) : ℂ)) *
      (X - C (Real.exp (-onsagerDispersion K t) : ℂ)) := by
  sorry

theorem ising_kaufman_block_eigenvalue_iff (K t : ℝ) (hK : 0 < K) (z : ℂ) :
    Module.End.HasEigenvalue (isingKaufmanBlock K t).mulVecLin z ↔
      z = ↑(Real.exp (onsagerDispersion K t)) ∨ z = ↑(Real.exp (-onsagerDispersion K t)) := by
  sorry

end Coelestis.CriticalPhenomena
