import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# BS-16 · Quantitative finite-grid refinement bridge

This module isolates the numerical estimate needed to pass from a continuum Berry
flux to a finite-grid Chern number.  The continuum integral is kept explicit and
is compared separately with a Riemann sum and with the lattice plaquette flux.
When the two errors and the target integer error fit inside one branch interval,
the finite-grid Chern number is forced to equal that integer.
-/

set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite

namespace Coelestis.SolidElectronic

open Coelestis.CondensedMatter

variable {K a n : Type*} [AddCommGroup K] [Fintype K]
variable [Fintype a] [Fintype n] [DecidableEq n]

/-- A two-error quantitative refinement estimate identifies the finite-grid Chern
number with a prescribed integer. -/
theorem lattice_chern_eq_of_two_refinement_errors
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (I : ℝ) (q : ℤ) (ε : ℝ)
    (hε : 0 < ε) (hbranch : 2 * ε < Real.pi)
    (hRiemann : |(∑ k, Ω k * ΔA) - I| < ε)
    (hFlux : |I - ∑ k, latticeBerryFlux u x y k| < ε)
    (hInteger : |I - 2 * Real.pi * q| < ε) :
    latticeChernNumber u x y = q := by
  apply latticeChernNumber_eq_of_riemann_sum_close u x y hLinkX hLinkY Ω ΔA q
  · have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_lt] at hRiemann hFlux ⊢
    constructor <;> linarith
  · have hpi : 0 < Real.pi := Real.pi_pos
    rw [abs_lt] at hRiemann hInteger ⊢
    constructor <;> linarith

end Coelestis.SolidElectronic
