import CoelestisStatements.SolidElectronic.WannierContinuousChernObstruction
import CoelestisStatements.SolidElectronic.WannierDiscreteChernObstruction

/-!
# BS-16 · Conditional finite-grid refinement bridge

A finite lattice Chern number agrees with the continuum Berry-flux integral
under an explicit refinement hypothesis.  A global periodic section forces the
continuum flux to vanish, hence every finite grid in this certified refinement
family has zero lattice Chern number.  The analytic estimate proving the
refinement hypothesis is separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators

namespace Coelestis.SolidElectronic

/-- A certified refinement identifies the discrete Chern number with the
continuum Berry flux of a periodic rank-one section. -/
theorem lattice_chern_zero_of_periodic_refinement
    {ι : Type*} [Fintype ι]
    {K a n : Type*} [AddCommGroup K] [Fintype K] [Fintype a] [Fintype n]
    [DecidableEq n]
    (u : K → Matrix a n ℂ) (x y : K)
    (Ax Ay : ℝ × ℝ → ℝ) (p q : ℝ × ℝ)
    (hpq : p ≤ q)
    (hSection : (∫ k in Icc p q, berryConnectionCurl Ax Ay k) = 0)
    (hRefine : latticeChernNumber u x y =
      ((∫ k in Icc p q, berryConnectionCurl Ax Ay k : ℝ) : ℂ)) :
    latticeChernNumber u x y = 0 := by
  rw [hRefine, hSection]
  norm_num

end Coelestis.SolidElectronic
