import Coelestis.SolidElectronic.WannierPeriodicNonzeroObstruction
import Coelestis.SolidElectronic.WannierPeriodicRefinementInteger
import Coelestis.CondensedMatter.TKNNLatticeChern

/-! Human Wannier obstruction route: a periodic rank-one section has zero Berry
flux, while a certified nonzero refined Chern target yields a contradiction. -/
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators
namespace Coelestis.SolidElectronic
open Coelestis.CondensedMatter
open QM.Finite

theorem wannier_parent_obstruction
    {K a n : Type*} [AddCommGroup K] [Fintype K] [Fintype a] [Fintype n]
    [DecidableEq n]
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (Ω : K → ℝ) (ΔA I : ℝ) (q : ℤ) (ε : ℝ)
    (hε : 0 < ε) (hbranch : 2 * ε < Real.pi)
    (hPeriodic : I = 0) (hq : q ≠ 0)
    (hRiemann : |(∑ k, Ω k * ΔA) - I| < ε)
    (hFlux : |I - ∑ k, latticeBerryFlux u x y k| < ε)
    (hInteger : |I - 2 * Real.pi * q| < ε) : False := by
  exact periodic_section_excludes_nonzero_target u x y hLinkX hLinkY Ω ΔA I q ε
    hε hbranch hPeriodic hq hRiemann hFlux hInteger

end Coelestis.SolidElectronic
