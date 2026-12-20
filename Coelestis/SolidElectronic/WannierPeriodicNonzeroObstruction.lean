import Coelestis.SolidElectronic.WannierPeriodicRefinementInteger
import Coelestis.CondensedMatter.TKNNLatticeChern

/-!
# BS-16 · Periodic section excludes a nonzero refined Chern target

A periodic rank-one section has zero continuum Berry flux.  When the certified
finite-grid refinement hypotheses hold, the target integer in the refinement
certificate must therefore be zero.  This packages the contradiction needed by
the parent Wannier obstruction statement while keeping every analytic error
bound explicit.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators

namespace Coelestis.SolidElectronic

open Coelestis.CondensedMatter
open QM.Finite

 theorem periodic_section_excludes_nonzero_target
    {K a n : Type*} [AddCommGroup K] [Fintype K] [Fintype a] [Fintype n]
    [DecidableEq n]
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA : ℝ) (I : ℝ) (q : ℤ) (ε : ℝ)
    (hε : 0 < ε) (hbranch : 2 * ε < Real.pi)
    (hPeriodic : I = 0)
    (hq : q ≠ 0)
    (hRiemann : |(∑ k, Ω k * ΔA) - I| < ε)
    (hFlux : |I - ∑ k, latticeBerryFlux u x y k| < ε)
    (hInteger : |I - 2 * Real.pi * q| < ε) : False := by
  have hzero := periodic_refinement_forces_zero_integer
    u x y hLinkX hLinkY Ω ΔA I q ε hε hbranch hPeriodic
    hRiemann hFlux hInteger
  have : q = 0 := by
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [hPeriodic] at hInteger
    have hqbound : |(2 * Real.pi : ℝ) * (q : ℝ)| < ε := by
      simpa [abs_sub_comm, abs_mul] using hInteger
    by_contra hq0
    have hqabs : (1 : ℝ) ≤ |(q : ℝ)| := by
      exact_mod_cast Int.one_le_abs hq0
    have hlarge : 2 * Real.pi ≤ |(2 * Real.pi : ℝ) * (q : ℝ)| := by
      rw [abs_mul]
      calc
        2 * Real.pi ≤ |(2 * Real.pi : ℝ)| := by rw [abs_of_pos (by positivity)]
        _ ≤ |(2 * Real.pi : ℝ)| * |(q : ℝ)| := by
          simpa using mul_le_mul_of_nonneg_left hqabs (abs_nonneg (2 * Real.pi : ℝ))
    linarith
  exact hq this

end Coelestis.SolidElectronic
