import CoelestisStatements.QuantumFieldTheory.WardLatticeMixedLongitudinal
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# QF-33 · Arbitrary longitudinal order on a finite Peierls lattice

Fix a real background link field and one site-diagonal gauge direction.
The first Ward identity at every translated background supplies a scalar
ODE for each entry of the inverse propagator along that path. Iterating
the derivative multiplies by the same endpoint difference at each order.
In matrix form this is the repeated commutator with the diagonal direction
and a power of the imaginary unit. The result reuses the finite weighted
Peierls model and its total matrix inverse. Its inverse-propagator
interpretation requires a nonzero partition function and an invertible
propagator. Transverse responses, non-Abelian gauge identities and
continuum limits remain outside the statement.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]

/-- Commutation with the diagonal generator of a site gauge direction. -/
def wardSiteDiagonalCommutator (α : ι → ℝ) (S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i => (α i : ℂ)) * S - S * Matrix.diagonal (fun i => (α i : ℂ))

/-- Each longitudinal derivative multiplies the inverse-propagator entry
by the same endpoint phase gradient. -/
theorem ward_full_longitudinal_iterated_entry (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α : ι → ℝ) (i j : ι) (n : ℕ) (t : ℝ) :
    iteratedDeriv n
      (fun s : ℝ => (wardFullPropagator w D (fun k l => B k l + s * (α k - α l)))⁻¹ i j) t =
      (Complex.I * ((α i : ℂ) - (α j : ℂ))) ^ n *
        (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹ i j := by
  sorry

/-- In matrix language the nth response is the nth diagonal commutator,
with one factor of the imaginary unit per longitudinal insertion. -/
theorem ward_full_longitudinal_iterated_commutator (w : σ → ℂ) (D : σ → Matrix ι ι ℂ)
    (B : ι → ι → ℝ) (α : ι → ℝ) (i j : ι) (n : ℕ) (t : ℝ) :
    iteratedDeriv n
      (fun s : ℝ => (wardFullPropagator w D (fun k l => B k l + s * (α k - α l)))⁻¹ i j) t =
      Complex.I ^ n * (((wardSiteDiagonalCommutator α)^[n])
        (wardFullPropagator w D (fun k l => B k l + t * (α k - α l)))⁻¹) i j := by
  sorry

end Coelestis.QuantumFieldTheory
