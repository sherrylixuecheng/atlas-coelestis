import Coelestis.SolidElectronic.WannierRefinementError
import Coelestis.SolidElectronic.WannierContinuousChernObstruction
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# BS-16 · Periodic-section refinement forces zero finite Chern number

This is the integer-valued form of the refinement bridge.  A periodic section
forces the continuum Berry flux to vanish.  If the Riemann, flux and integer
errors are all below the branch margin, the certified finite-grid Chern number
is therefore the zero integer.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators
open QM.Finite

namespace Coelestis.SolidElectronic

open Coelestis.CondensedMatter

 theorem periodic_refinement_forces_zero_integer
    {K a n : Type*} [AddCommGroup K] [Fintype K] [Fintype a] [Fintype n]
    [DecidableEq n]
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (I : ℝ) (q : ℤ) (ε : ℝ)
    (hε : 0 < ε) (hbranch : 2 * ε < Real.pi)
    (hPeriodic : I = 0)
    (hRiemann : |(∑ k, Ω k * ΔA) - I| < ε)
    (hFlux : |I - ∑ k, latticeBerryFlux u x y k| < ε)
    (hInteger : |I - 2 * Real.pi * q| < ε) :
    latticeChernNumber u x y = 0 := by
  have hq : q = 0 := by
    rw [hPeriodic] at hInteger
    have hpi : 0 < Real.pi := Real.pi_pos
    have hqbound : |(2 * Real.pi : ℝ) * (q : ℝ)| < ε := by
      simpa [abs_sub_comm, abs_mul] using hInteger
    by_contra hq0
    have hqabs : (1 : ℝ) ≤ |(q : ℝ)| := by
      exact_mod_cast Int.one_le_abs hq0
    have htwo : (2 : ℝ) ≤ |(2 * Real.pi : ℝ)| := by
      rw [abs_of_pos (by positivity)]
      nlinarith [Real.pi_gt_three]
    have : 2 * Real.pi ≤ |(2 * Real.pi : ℝ) * (q : ℝ)| := by
      rw [abs_mul]
      calc
        2 * Real.pi ≤ |(2 * Real.pi : ℝ)| := by
          rw [abs_of_pos (by positivity)]
        _ ≤ |(2 * Real.pi : ℝ)| * |(q : ℝ)| := by
          simpa using mul_le_mul_of_nonneg_left hqabs (abs_nonneg (2 * Real.pi : ℝ))
    linarith
  subst q
  apply Coelestis.SolidElectronic.lattice_chern_eq_of_two_refinement_errors
    u x y hLinkX hLinkY Ω ΔA I 0 ε hε hbranch
  · exact hRiemann
  · exact hFlux
  · simpa using hInteger

end Coelestis.SolidElectronic
