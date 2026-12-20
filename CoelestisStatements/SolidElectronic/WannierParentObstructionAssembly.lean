import CoelestisStatements.CondensedMatter.TKNNLatticeChern
import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators
open Matrix QM.Finite
namespace Coelestis.SolidElectronic
open Coelestis.CondensedMatter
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
  sorry
end Coelestis.SolidElectronic
