import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianGreenResolvent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local coupling dependence of the finite-time Dirac determinant

The prepared homogeneous solution satisfies a Cauchy Volterra identity
relative to any nearby parameter. On the finite interval the exact
normalized modes give a uniform bound on the inverse Cauchy integral.
The difference quotient therefore converges to the explicit forced
variation. The final spectral row stays fixed in this argument.

The resulting local determinant comparison concerns a fixed-boundary
finite-time Dirac block. The physical boundary-row change is a separate
finite-rank factor. Catalogue parent QF-25.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Interval Matrix Topology

namespace Coelestis.QuantumFieldTheory

/-- Exact negative-band preparation is compatible with one fixed
incoming vector for every real slope, including zero slope. -/
theorem schwinger_prepared_dirac_parameter_family (b k M : ℝ) (hM : 0 < M) :
    ∃ u v : ℝ → ℝ → ℂ,
      (∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z)) ∧
      (∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1) ∧
      (∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0) ∧
      (∀ z, schwingerPositiveEnergyWeight k M (u z 0) (v z 0) = 0) := by
  sorry



/-- Differentiating a prepared terminal coefficient in the real
slope parameter gives the terminal coefficient of the Cauchy
solution of its forced variation. All modes share the initial data
and remain normalized. The outgoing spectral row stays fixed. -/
theorem schwinger_prepared_terminal_parameter_derivative
    (b k M p T z : ℝ) (hT : 0 ≤ T)
    (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u z 0 ∧ v w 0 = v z 0) :
    ∃ f g : C(ℝ, ℂ),
      (∀ t, f t = -I * (t : ℂ) * u z t ∧ g t = I * (t : ℂ) * v z t) ∧
      let G := schwingerDiracCauchyGreen (u z) (v z) ((f, g), (0, 0))
      HasDerivAt (fun w : ℝ => schwingerNegativeBandAmplitude p M (u w T) (v w T))
        (schwingerNegativeBandAmplitude p M (G T).1 (G T).2) z := by
  sorry



/-- The physical outgoing overlap has the fixed-row Green-trace
logarithmic derivative, expressed without choosing a log branch. -/
theorem schwinger_prepared_fixed_row_overlap_derivative
    (b k M p T z : ℝ) (hT : 0 ≤ T) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u z 0 ∧ v w 0 = v z 0)
    (hα : schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0) :
    let a := fun w => schwingerNegativeBandAmplitude p M (u w T) (v w T)
    let β := schwingerNegativeBandAmplitude p M (-star (v z T)) (star (u z T))
    let c := -(∫ t in 0..T, Matrix.trace
      (schwingerDiracGreenCoincidence (u z) (v z) (a z) β t *
        schwingerDiracSlopePerturbation 1 t))
    HasDerivAt a (a z * c) z := by
  sorry



/-- The fixed-row vacuum-normalized boundary determinant equals the
bulk regularized determinant on the invertible real segment inside
the Neumann disk. The hypothesis on the fixed-row coefficient keeps
the quotient continuous throughout the segment. -/
theorem schwinger_fixed_row_bulk_det_eq_boundary_ratio
    (b k M p T r : ℝ) (hT : 0 < T) (hr : 0 < r)
    (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u 0 0 ∧ v w 0 = v 0 0)
    (A : Lp ℂ 2 (schwingerDiracTimeMeasure T) →L[ℂ] Lp ℂ 2 (schwingerDiracTimeMeasure T))
    (hSquare : (A * A).IsTraceClass) (hrA : r < 1 / (1 + ‖A‖)) :
    let μ := schwingerDiracTimeMeasure T
    let a := fun w => schwingerNegativeBandAmplitude p M (u w T) (v w T)
    let β := fun w => schwingerNegativeBandAmplitude p M (-star (v w T)) (star (u w T))
    let P := schwingerDiracSlopePerturbation 1
    let Q := fun t : ℝ => P (max 0 (min T t))
    let K := schwingerDiracMixedPerturbationKernel (u 0) (v 0) (a 0) (β 0) Q
    let c := -(∫ t in 0..T, Matrix.trace
      (schwingerDiracGreenCoincidence (u 0) (v 0) (a 0) (β 0) t * P t))
    (∀ w ∈ Set.Icc 0 r, a w ≠ 0) →
    (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
        fun x => ∫ y, K (x, y) * f y ∂μ) →
    ∀ z ∈ Set.Icc 0 r,
      schwingerLocalRegularizedDet A hSquare c (z : ℂ) = a z / a 0 ∧
      schwingerLocalRegularizedDet A hSquare c (z : ℂ) =
        schwingerDiracBoundaryRatioDet p p M T (u z) (v z) (u 0) (v 0) := by
  sorry

/-- A nonzero baseline coefficient yields a genuine nonempty
coupling interval for the fixed-row equality. The Hilbert–Schmidt
baseline operator is constructed from the unit-slope Green kernel,
and continuity of the prepared coefficient supplies invertibility
on a sufficiently small closed interval. -/
theorem schwinger_fixed_row_bulk_det_exists_local_interval
    (b k M p T : ℝ) (hT : 0 < T) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ w, IsSchwingerDiracMode (b + w) k M (u w) (v w))
    (hNorm : ∀ w t, Complex.normSq (u w t) + Complex.normSq (v w t) = 1)
    (hInit : ∀ w, u w 0 = u 0 0 ∧ v w 0 = v 0 0)
    (hα₀ : schwingerNegativeBandAmplitude p M (u 0 T) (v 0 T) ≠ 0) :
    let μ := schwingerDiracTimeMeasure T
    let a := fun w => schwingerNegativeBandAmplitude p M (u w T) (v w T)
    let β := schwingerNegativeBandAmplitude p M (-star (v 0 T)) (star (u 0 T))
    let P := schwingerDiracSlopePerturbation 1
    let Q := fun t : ℝ => P (max 0 (min T t))
    let K := schwingerDiracMixedPerturbationKernel (u 0) (v 0) (a 0) β Q
    let c := -(∫ t in 0..T, Matrix.trace
      (schwingerDiracGreenCoincidence (u 0) (v 0) (a 0) β t * P t))
    ∃ (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (_hA : A.IsHilbertSchmidt)
      (hSquare : (A * A).IsTraceClass) (r : ℝ),
      0 < r ∧ r < 1 / (1 + ‖A‖) ∧
      (∀ w ∈ Set.Icc 0 r, a w ≠ 0) ∧
      (∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
          fun x => ∫ y, K (x, y) * f y ∂μ) ∧
      ∀ z ∈ Set.Icc 0 r, schwingerLocalRegularizedDet A hSquare c (z : ℂ) =
        schwingerDiracBoundaryRatioDet p p M T (u z) (v z) (u 0) (v 0) := by
  sorry

end Coelestis.QuantumFieldTheory

