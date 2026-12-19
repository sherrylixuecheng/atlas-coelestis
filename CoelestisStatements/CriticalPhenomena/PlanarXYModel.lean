import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Basic

/-!
# Finite free-box planar XY model (CP-22)

Independent uniform angles in turns specify the reference law. Each internal
nearest-neighbor bond contributes its cosine spin product once at unit coupling.
The finite correlation is the normalized Gibbs integral of the real spin product.
This module supplies the definitions for the draft phase-transition statement.
-/

open MeasureTheory
open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The vertices of the free square box of radius `n`. -/
def planarXYBox (n : ℕ) : Finset (ℤ × ℤ) :=
  let side := Finset.Icc (-(n : ℤ)) (n : ℤ)
  side.product side

/-- An angle in turns, extended by zero for endpoints outside the box. -/
def planarXYAngle (n : ℕ) (θ : ↥(planarXYBox n) → ℝ) (x : ℤ × ℤ) : ℝ :=
  if h : x ∈ planarXYBox n then θ ⟨x, h⟩ else 0

/-- Real part of the product of the spin at `x` and the conjugate spin at `y`. -/
noncomputable def planarXYDot (n : ℕ) (θ : ↥(planarXYBox n) → ℝ)
    (x y : ℤ × ℤ) : ℝ :=
  Real.cos (2 * Real.pi * (planarXYAngle n θ x - planarXYAngle n θ y))

/-- Positive Boltzmann weight, counting each internal bond once. -/
noncomputable def planarXYWeight (n : ℕ) (β : ℝ) (θ : ↥(planarXYBox n) → ℝ) : ℝ :=
  Real.exp (β * ∑ x ∈ planarXYBox n,
    ((if x + (1, 0) ∈ planarXYBox n then planarXYDot n θ x (x + (1, 0)) else 0) +
     (if x + (0, 1) ∈ planarXYBox n then planarXYDot n θ x (x + (0, 1)) else 0)))

/-- Independent uniform reference angles in turns. -/
noncomputable def planarXYReference (n : ℕ) : Measure (↥(planarXYBox n) → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Set.Icc 0 1))

/-- The normalized finite-volume two-point function. At fixed endpoints the
exhaustion eventually puts both endpoints in the box. -/
noncomputable def planarXYCorrelation (n : ℕ) (β : ℝ) (x y : ℤ × ℤ) : ℝ :=
  (∫ θ, planarXYDot n θ x y * planarXYWeight n β θ ∂planarXYReference n) /
    (∫ θ, planarXYWeight n β θ ∂planarXYReference n)

/-- Square radius of the displacement between two lattice sites. -/
def planarXYRadius (x y : ℤ × ℤ) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

end Coelestis.CriticalPhenomena
