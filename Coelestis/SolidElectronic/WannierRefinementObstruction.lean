import Coelestis.SolidElectronic.WannierFiniteRefinementBridge

/-!
# BS-16 · Refinement obstruction to a periodic Wannier frame

A certified continuum-to-grid refinement identifies the finite lattice Chern number
with the Berry flux of a periodic rank-one section.  The periodic section therefore
cannot coexist with a nonzero finite-grid Chern number.  The refinement identity is
kept explicit because its analytic estimate is a separate theorem.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace Coelestis.SolidElectronic

/-- A nonzero finite-grid Chern number obstructs a periodic section whenever the
certified refinement identifies it with that section's Berry flux. -/
theorem periodic_wannier_section_obstructed_of_refined_nonzero_chern
    {ι : Type*} [Fintype ι]
    {K a n : Type*} [AddCommGroup K] [Fintype K] [Fintype a] [Fintype n]
    [DecidableEq n]
    (u : K → Matrix a n ℂ) (x y : K)
    (Ax Ay : ℝ × ℝ → ℝ) (p q : ℝ × ℝ)
    (hpq : p ≤ q)
    (hRefine : latticeChernNumber u x y =
      ((∫ k in Icc p q, berryConnectionCurl Ax Ay k : ℝ) : ℂ))
    (hc : latticeChernNumber u x y ≠ 0) :
    ¬ ((∫ k in Icc p q, berryConnectionCurl Ax Ay k) = 0) := by
  intro hzero
  apply hc
  rw [hRefine, hzero]
  norm_num

end Coelestis.SolidElectronic
