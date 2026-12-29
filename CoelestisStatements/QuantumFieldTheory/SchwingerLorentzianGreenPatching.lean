import CoelestisStatements.QuantumFieldTheory.SchwingerLorentzianGreenCoupling
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedEdgeBands

/-!
# Finite products of locally regularized Dirac determinants

For one fixed outgoing row and an invertible compact coupling path,
a positive minimum of the terminal coefficient controls each Green
inverse. A sufficiently fine mesh therefore puts every step inside
its own Neumann disk. The local operator determinants multiply to
the normalized boundary determinant. Changing the outgoing row at
the terminal coupling contributes a separate boundary factor.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped BigOperators Interval Matrix

namespace Coelestis.QuantumFieldTheory

abbrev SchwingerDiracTimeOperator (T : ℝ) :=
  Lp ℂ 2 (schwingerDiracTimeMeasure T) →L[ℂ] Lp ℂ 2 (schwingerDiracTimeMeasure T)

/-- The operator at this node is the mixed Green kernel composed
with the unit-slope perturbation. Clamping extends the multiplier
outside the support of the restricted time measure. -/
def IsSchwingerFixedRowBulkBase (p M T : ℝ) (u v : ℝ → ℂ)
    (A : SchwingerDiracTimeOperator T) : Prop :=
  let μ := schwingerDiracTimeMeasure T
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
  let Q := fun t : ℝ => schwingerDiracSlopePerturbation 1 (max 0 (min T t))
  let K := schwingerDiracMixedPerturbationKernel u v α β Q
  ∀ f : Lp ℂ 2 μ, ((A f : Lp ℂ 2 μ) : ℝ × Fin 2 → ℂ) =ᵐ[μ]
    fun x => ∫ y, K (x, y) * f y ∂μ

/-- Local trace-series determinant with its unit-slope diagonal
counterterm at the left endpoint of the step. -/
noncomputable def schwingerFixedRowBulkStep (p M T r : ℝ) (u v : ℝ → ℂ)
    (A : SchwingerDiracTimeOperator T) (hSquare : (A * A).IsTraceClass) : ℂ :=
  let α := schwingerNegativeBandAmplitude p M (u T) (v T)
  let β := schwingerNegativeBandAmplitude p M (-star (v T)) (star (u T))
  let c := -(∫ t in 0..T, Matrix.trace
    (schwingerDiracGreenCoincidence u v α β t * schwingerDiracSlopePerturbation 1 t))
  schwingerLocalRegularizedDet A hSquare c (r : ℂ)

/-- The product depends on the actual kernel operators and diagonal
counterterms at the partition nodes. -/
noncomputable def schwingerFixedRowBulkProduct (p M T : ℝ) (u v : ℝ → ℝ → ℂ)
    (n : ℕ) (w : ℕ → ℝ) (A : ℕ → SchwingerDiracTimeOperator T)
    (hSquare : ∀ i, (A i * A i).IsTraceClass) : ℂ :=
  ∏ i ∈ Finset.range n,
    schwingerFixedRowBulkStep p M T (w (i + 1) - w i) (u (w i)) (v (w i))
      (A i) (hSquare i)

/-- One uniform operator bound suffices at every invertible node on
the compact coupling interval. -/
theorem schwinger_fixed_row_bulk_uniform_baseline
    (b k M p T r : ℝ) (hT : 0 < T) (hr : 0 < r) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hInv : ∀ z ∈ Icc (0 : ℝ) r,
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0) :
    ∃ C ≥ 0, ∀ z ∈ Icc (0 : ℝ) r,
      ∃ A : SchwingerDiracTimeOperator T, A.IsHilbertSchmidt ∧
        ‖A‖ ≤ C ∧ IsSchwingerFixedRowBulkBase p M T (u z) (v z) A := by
  sorry

/-- Any partition with invertible nodes, invertible step intervals,
and the local Neumann bounds gives the same normalized product.
The terminal spectral row may be changed by a mixed-boundary
determinant at fixed final bulk operator. -/
theorem schwinger_fixed_row_bulk_product_eq_boundary_ratio
    (b k M p pOut T r : ℝ) (hT : 0 < T) (hr : 0 < r) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hInv : ∀ z ∈ Icc (0 : ℝ) r,
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0)
    (n : ℕ) (w : ℕ → ℝ) (hw₀ : w 0 = 0) (hwr : w n = r)
    (hNodes : ∀ i ≤ n, w i ∈ Icc (0 : ℝ) r)
    (A : ℕ → SchwingerDiracTimeOperator T)
    (hSquare : ∀ i, (A i * A i).IsTraceClass)
    (hBase : ∀ i < n, IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i))
    (hStep : ∀ i < n, 0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) :
    schwingerFixedRowBulkProduct p M T u v n w A hSquare =
      schwingerDiracBoundaryRatioDet p p M T (u r) (v r) (u 0) (v 0) ∧
    schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u r) (v r) *
      schwingerFixedRowBulkProduct p M T u v n w A hSquare =
      schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u 0) (v 0) := by
  sorry

/-- A compact invertible coupling path admits a uniform partition
with actual Hilbert–Schmidt Green operators and admissible steps.
In the zero-slope vacuum setup the physical terminal row is
`pOut = k + r * T`. -/
theorem schwinger_fixed_row_bulk_product_exists
    (b k M p pOut T r : ℝ) (hT : 0 < T) (hr : 0 < r) (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode (b + z) k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hInv : ∀ z ∈ Icc (0 : ℝ) r,
      schwingerNegativeBandAmplitude p M (u z T) (v z T) ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → SchwingerDiracTimeOperator T)
      (hSquare : ∀ i, (A i * A i).IsTraceClass),
      let w := fun i : ℕ => (i : ℝ) * r / n
      0 < n ∧
      (∀ i < n, (A i).IsHilbertSchmidt ∧
        IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i) ∧
        0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) ∧
      schwingerFixedRowBulkProduct p M T u v n w A hSquare =
        schwingerDiracBoundaryRatioDet p p M T (u r) (v r) (u 0) (v 0) ∧
      schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u r) (v r) *
        schwingerFixedRowBulkProduct p M T u v n w A hSquare =
        schwingerDiracBoundaryRatioDet pOut p M T (u r) (v r) (u 0) (v 0) := by
  sorry

/-- If a normalized state has zero negative-band coefficient in the
reference row, its positive-band Bloch vector is that of the row.
Its weight in another row is the cosine of the change in frame angle,
scaled to a probability. -/
theorem schwinger_fixed_row_null_weight_angle
    (p pRef M : ℝ) (hM : 0 < M) (u v : ℂ)
    (hNorm : Complex.normSq u + Complex.normSq v = 1)
    (hNull : schwingerNegativeBandAmplitude pRef M u v = 0) :
    2 * schwingerPositiveEnergyWeight p M u v - 1 =
      Real.cos (Real.arctan (pRef / M) - Real.arctan (p / M)) := by
  sorry

/-- Holding the spectral row at any momentum above the actual
terminal momentum gives a nonzero coefficient throughout a
nondecreasing, negatively prepared Dirac sweep. -/
theorem schwinger_fixed_upper_row_nonzero
    (b k M T pRef : ℝ) (hb : 0 ≤ b) (hM : 0 < M) (hT : 0 ≤ T)
    (hUpper : k + b * T ≤ pRef) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hPrep : schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0) :
    schwingerNegativeBandAmplitude pRef M (u T) (v T) ≠ 0 := by
  sorry

/-- The vacuum at zero slope has unit survival modulus at its own row. -/
theorem schwinger_prepared_zero_slope_unit_modulus
    (k M T : ℝ) (hM : 0 < M) (hT : 0 ≤ T) (u v : ℝ → ℂ)
    (hMode : IsSchwingerDiracMode 0 k M u v)
    (hNorm : ∀ t, Complex.normSq (u t) + Complex.normSq (v t) = 1)
    (hPrep : schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0) :
    ‖schwingerNegativeBandAmplitude k M (u T) (v T)‖ = 1 := by
  sorry

/-- The physical finite-time mode has a vacuum-relative bulk product
for every positive terminal slope. The largest terminal momentum
is the fixed row during coupling, and the initial factor corrects
the zero-field operator to the vacuum's own row. -/
theorem schwinger_prepared_bulk_vacuum_product
    (k M T r : ℝ) (hM : 0 < M) (hT : 0 < T) (hr : 0 < r)
    (u v : ℝ → ℝ → ℂ)
    (hMode : ∀ z, IsSchwingerDiracMode z k M (u z) (v z))
    (hNorm : ∀ z t, Complex.normSq (u z t) + Complex.normSq (v z t) = 1)
    (hInit : ∀ z, u z 0 = u 0 0 ∧ v z 0 = v 0 0)
    (hPrep : ∀ z, schwingerPositiveEnergyWeight k M (u z 0) (v z 0) = 0) :
    ∃ (n : ℕ) (A : ℕ → SchwingerDiracTimeOperator T)
      (hSquare : ∀ i, (A i * A i).IsTraceClass),
      let p := k + r * T
      let w := fun i : ℕ => (i : ℝ) * r / n
      0 < n ∧
      (∀ i < n, (A i).IsHilbertSchmidt ∧
        IsSchwingerFixedRowBulkBase p M T (u (w i)) (v (w i)) (A i) ∧
        0 < w (i + 1) - w i ∧ w (i + 1) - w i < 1 / (1 + ‖A i‖)) ∧
      schwingerFixedRowBulkProduct p M T u v n w A hSquare *
        schwingerDiracBoundaryRatioDet p k M T (u 0) (v 0) (u 0) (v 0) =
        schwingerDiracBoundaryRatioDet p k M T (u r) (v r) (u 0) (v 0) := by
  sorry

end Coelestis.QuantumFieldTheory
