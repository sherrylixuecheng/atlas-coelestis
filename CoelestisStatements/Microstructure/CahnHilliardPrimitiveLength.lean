import CoelestisStatements.Microstructure.CahnHilliardProjectedFlux
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# MK-15 · Flux variation of the periodic primitive length

In one dimension the mean-zero primitive is the periodic negative Sobolev
representative of a mean-zero concentration field. For a conservation law
with zero-mean flux, centered integration of the equation gives precisely
the flux as the time derivative of the representative. Differentiate the
squared spatial norm and normalize. This supplies the length-rate projection
in the coarsening estimate. The spatial energy-length interpolation is
still a separate inequality.
-/

set_option autoImplicit false
open Filter Function Set MeasureTheory
open scoped Topology

namespace Coelestis.Microstructure

/-- Primitive initialized at the left endpoint of a period. -/
noncomputable def chPrimitive (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, c t y

/-- Subtract the cell average from the primitive. -/
noncomputable def chCenteredPrimitive (D : ℝ) (c : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  chPrimitive c t x - (∫ y in (0 : ℝ)..D, chPrimitive c t y) / D

/-- The spatial L² norm of the centered primitive. -/
noncomputable def chPrimitiveLength (D : ℝ) (c : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..D, chCenteredPrimitive D c t x ^ 2)

/-- The centered primitive evolves by the flux before any normalization. -/
theorem ch_centered_primitive_time_deriv
    (D : ℝ) (hD : 0 < D) (c ct j : ℝ → ℝ → ℝ)
    (hc : Continuous (uncurry c)) (hct : Continuous (uncurry ct)) (hj : Continuous (uncurry j))
    (hTime : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hSpace : ∀ t x, HasDerivAt (j t) (ct t x) x)
    (hMean : ∀ t, (∫ x in (0 : ℝ)..D, j t x) = 0)
    (t x : ℝ) :
    HasDerivAt (fun s => chCenteredPrimitive D c s x) (j t x) t := by
  sorry

/-- Nonzero primitive length has a normalized projection as its time derivative. -/
theorem ch_primitive_length_projection
    (D : ℝ) (hD : 0 < D) (c ct j : ℝ → ℝ → ℝ)
    (hc : Continuous (uncurry c)) (hct : Continuous (uncurry ct)) (hj : Continuous (uncurry j))
    (hTime : ∀ t x, HasDerivAt (fun s => c s x) (ct t x) t)
    (hSpace : ∀ t x, HasDerivAt (j t) (ct t x) x)
    (hMean : ∀ t, (∫ x in (0 : ℝ)..D, j t x) = 0)
    (t : ℝ) (hL : 0 < chPrimitiveLength D c t) :
    let g := fun x => chCenteredPrimitive D c t x / chPrimitiveLength D c t
    Continuous g ∧ (∫ x in (0 : ℝ)..D, g x ^ 2) = 1 ∧
      HasDerivAt (chPrimitiveLength D c) (∫ x in (0 : ℝ)..D, j t x * g x) t := by
  sorry

/-- The coarsening lower bound with the actual primitive length, conditional
on the remaining spatial energy-length interpolation. -/
theorem cahnHilliard_primitive_coarsening {D T κ : ℝ} (hD : 0 < D) (hT : 0 ≤ T)
    {c : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hC : ContDiff ℝ 4 (uncurry c)) (hf : ContDiff ℝ 3 f)
    (hPer : ∀ t x, c t (x + D) = c t x)
    (hPDE : ∀ t x, deriv (fun s => c s x) t =
      deriv (deriv (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)) x)
    (hPot : ∀ t, Differentiable ℝ (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t))
    (hPotEnd : ∀ t, Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t D =
      Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t 0)
    (hFlux : ∀ t, Differentiable ℝ
      (deriv (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)))
    (hCJ : Continuous (uncurry (fun t => deriv
      (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t))))
    (hCt : Continuous (uncurry (fun t => deriv (deriv
      (Coelestis.PhaseTransformations.cahnHilliardPotential f κ c t)))))
    (hE : ∀ t ∈ Icc 0 T, 0 < Coelestis.PhaseTransformations.cahnHilliardEnergy f κ D c t)
    (hInt : ∀ t ∈ Icc 0 T, 1 ≤ Coelestis.PhaseTransformations.cahnHilliardEnergy f κ D c t *
      chPrimitiveLength D c t)
    (hlong : 128 * chPrimitiveLength D c 0 ^ 3 ≤ 3 * T) :
    3 * T / 128 ≤ (∫ t in (0 : ℝ)..T,
      Coelestis.PhaseTransformations.cahnHilliardEnergy f κ D c t ^ 2) ^ 3 := by
  sorry

end Coelestis.Microstructure
